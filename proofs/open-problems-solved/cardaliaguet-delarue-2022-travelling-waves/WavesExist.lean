/-
WavesExist.lean: formalisation of Lemma 3 (existence of travelling waves) from section 6.2
of swarm6/agenda/package-24/SELECTION.md.

Covers:
1. Auxiliary sequence `h_seq μ n = 1 - e^{-n μ}`, recurrence `b_coeff J' k μ n`,
   Catalan majorant `B_seq C n = C^{n-1} * catalan (n-1) ≤ (4C)^{n-1}`, and exact bound
   `|b_n| ≤ (4C)^{n-1}` with `C = J'(1 + k) / η^2`.
2. Convergence of the power series `F(z) = ∑' n, b_n z^n` and its derivative
   `F'(z) = ∑' n, n b_n z^{n-1}` on `|z| ≤ 1/(8C)`, positivity of `F` and `F'` for small
   positive `z`, and the exact Cauchy-product delay ODE identity:
   `f(ξ) = F(r e^{μ ξ})` satisfies (T) on `(-∞, 0]` with `f > 0`, `f' > 0`, `f → 0` at `-∞`.
3. Delay-ODE continuation & qualitative lemmas of Lemma 3:
   - `no_first_zero_d`: `d(ξ) = f(ξ) - f(ξ - 1) > 0` and `f'(ξ) > 0` while `f < 1`.
   - `no_supercritical_limit`: if `f < 1` everywhere and `d → 0`, then `1 - J' * L < S`
     (rules out `1 - J' ∈ B ∪ C` and proves `1 - J' * L < S` for `S ∈ B`).
   - `trapping_estimate`: `D ≤ lam * (D + η₁) → D ≤ lam * η₁ / (1 - lam)`.
   - `connectedness_step`: nonempty `C = [1 - J', 1) \ (A ∪ B)` not containing `1 - J'`.
   - `mu_upper_bound_near_one`: quantitative bound `μ < 3h` and `S μ < 4h` for small `h = 1 - S`.
   - `d_lt_theta_f`: the barrier argument `d(ξ) < θ f(ξ)` everywhere for `θ = 4h` and small `h`.

Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

set_option linter.all false

namespace FamaWavesExist

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

/-! ## 1. Recurrence coefficients and Catalan majorant -/

/-- `h_n = 1 - e^{-n μ}` from Lemma 3. -/
noncomputable def hSeq (μ : ℝ) (n : ℕ) : ℝ :=
  1 - Real.exp (-(n : ℝ) * μ)

lemma hSeq_zero (μ : ℝ) : hSeq μ 0 = 0 := by simp [hSeq]

lemma hSeq_pos {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) : 0 < hSeq μ n := by
  unfold hSeq
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(n : ℝ) * μ < 0)]

lemma hSeq_lt_one (μ : ℝ) (n : ℕ) : hSeq μ n < 1 := by
  unfold hSeq
  linarith [Real.exp_pos (-(n : ℝ) * μ)]

lemma hSeq_nonneg {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : 0 ≤ hSeq μ n := by
  cases n with
  | zero => simp [hSeq]
  | succ n => exact (hSeq_pos hμ (Nat.succ_pos n)).le

lemma hSeq_two_denom {μ : ℝ} :
    2 * hSeq μ 1 - hSeq μ 2 = (hSeq μ 1) ^ 2 := by
  unfold hSeq
  have heq : Real.exp (-((2 : ℕ) : ℝ) * μ) = (Real.exp (-((1 : ℕ) : ℝ) * μ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [heq]; ring

lemma hSeq_denom_step {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * hSeq μ 1 - hSeq μ n < ((n + 1 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (n + 1) := by
  unfold hSeq
  have hdiff : ((n + 1 : ℕ) : ℝ) * (1 - Real.exp (-((1 : ℕ) : ℝ) * μ)) -
      (1 - Real.exp (-((n + 1 : ℕ) : ℝ) * μ)) -
      ((n : ℝ) * (1 - Real.exp (-((1 : ℕ) : ℝ) * μ)) -
        (1 - Real.exp (-(n : ℝ) * μ))) =
      (1 - Real.exp (-μ)) * (1 - Real.exp (-(n : ℝ) * μ)) := by
    have he1 : Real.exp (-((1 : ℕ) : ℝ) * μ) = Real.exp (-μ) := by simp
    have he2 : Real.exp (-((n + 1 : ℕ) : ℝ) * μ) = Real.exp (-(n : ℝ) * μ) * Real.exp (-μ) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [he1, he2]; push_cast; ring
  have hpos : 0 < (1 - Real.exp (-μ)) * (1 - Real.exp (-(n : ℝ) * μ)) := by
    apply mul_pos
    · linarith [Real.exp_lt_one_iff.mpr (by linarith : -μ < 0)]
    · have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(n : ℝ) * μ < 0)]
  linarith

lemma hSeq_denom_ge_sq {μ : ℝ} (hμ : 0 < μ) :
    ∀ n : ℕ, 2 ≤ n → (hSeq μ 1) ^ 2 ≤ (n : ℝ) * hSeq μ 1 - hSeq μ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h2 : n + 1 = 2
    · rw [h2]; exact hSeq_two_denom.symm.le
    · have hn2 : 2 ≤ n := by omega
      exact (ih hn2).trans (hSeq_denom_step hμ (by omega)).le

lemma hSeq_denom_pos {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) * hSeq μ 1 - hSeq μ n :=
  (sq_pos_of_pos (hSeq_pos hμ (by omega))).trans_le (hSeq_denom_ge_sq hμ n hn)

/-- Key algebraic relation for the Cauchy product:
    if `S * μ = h_1`, then `S * (n * μ) - h_n = n * h_1 - h_n`. -/
lemma S_mul_n_mu_sub {S μ : ℝ} (hμ : S * μ = hSeq μ 1) (n : ℕ) :
    S * ((n : ℝ) * μ) - hSeq μ n = (n : ℝ) * hSeq μ 1 - hSeq μ n := by
  rw [← hμ]; ring

/-- Power-series coefficients `b_n` of `F(z) = ∑ b_n z^n` from Lemma 3:
    `b_0 = 0`, `b_1 = 1`, and for `n ≥ 2`:
    `(n h_1 - h_n) b_n = J' ∑_{a + c = n, a, c ≥ 1} (k h_a - 1) b_a b_c h_c`. -/
noncomputable def bCoeff (J' k μ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (J' / (((n + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (n + 2))) *
      ∑ a ∈ (Finset.Ico 1 (n + 2)).attach,
        (k * hSeq μ a.1 - 1) * bCoeff J' k μ a.1 * bCoeff J' k μ (n + 2 - a.1) * hSeq μ (n + 2 - a.1)
termination_by n => n
decreasing_by
  · have := (Finset.mem_Ico.mp a.2).2; omega
  · have := (Finset.mem_Ico.mp a.2).1; omega

@[simp] lemma bCoeff_zero (J' k μ : ℝ) : bCoeff J' k μ 0 = 0 := by unfold bCoeff; rfl
@[simp] lemma bCoeff_one (J' k μ : ℝ) : bCoeff J' k μ 1 = 1 := by unfold bCoeff; rfl

lemma bCoeff_succ_succ (J' k μ : ℝ) (n : ℕ) :
    bCoeff J' k μ (n + 2) =
      (J' / (((n + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (n + 2))) *
        ∑ a ∈ Finset.Ico 1 (n + 2),
          (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) * hSeq μ (n + 2 - a) := by
  rw [bCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (n + 2)) fun a =>
    (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) * hSeq μ (n + 2 - a)

/-- Catalan majorant sequence: `B_0 = 0`, `B_1 = 1`, `B_n = C ∑_{a=1}^{n-1} B_a B_{n-a}`. -/
noncomputable def BSeq (C : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => C * ∑ a ∈ (Finset.Ico 1 (n + 2)).attach, BSeq C a.1 * BSeq C (n + 2 - a.1)
termination_by n => n
decreasing_by
  · have := (Finset.mem_Ico.mp a.2).2; omega
  · have := (Finset.mem_Ico.mp a.2).1; omega

@[simp] lemma BSeq_zero (C : ℝ) : BSeq C 0 = 0 := by unfold BSeq; rfl
@[simp] lemma BSeq_one (C : ℝ) : BSeq C 1 = 1 := by unfold BSeq; rfl

lemma BSeq_succ_succ (C : ℝ) (n : ℕ) :
    BSeq C (n + 2) = C * ∑ a ∈ Finset.Ico 1 (n + 2), BSeq C a * BSeq C (n + 2 - a) := by
  rw [BSeq]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (n + 2)) fun a => BSeq C a * BSeq C (n + 2 - a)

/-- Closed form: `B_n = C^{n-1} * catalan (n-1)` for all `n ≥ 1`. -/
lemma BSeq_eq_catalan (C : ℝ) :
    ∀ n : ℕ, 1 ≤ n → BSeq C n = C ^ (n - 1) * (catalan (n - 1) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp
    | m + 2 =>
      rw [BSeq_succ_succ]
      have hsum : ∑ a ∈ Finset.Ico 1 (m + 2), BSeq C a * BSeq C (m + 2 - a) =
          C ^ m * ∑ a ∈ Finset.Ico 1 (m + 2), (catalan (a - 1) : ℝ) * (catalan (m + 1 - a) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
        have ha2 : a < m + 2 := (Finset.mem_Ico.mp ha).2
        rw [ih a (by omega) ha1, ih (m + 2 - a) (by omega) (by omega)]
        have hsub : m + 2 - a - 1 = m + 1 - a := by omega
        rw [hsub]
        have hpow : C ^ (a - 1) * C ^ (m + 1 - a) = C ^ m := by
          rw [← pow_add]; congr 1; omega
        calc C ^ (a - 1) * (catalan (a - 1) : ℝ) * (C ^ (m + 1 - a) * (catalan (m + 1 - a) : ℝ))
            = (C ^ (a - 1) * C ^ (m + 1 - a)) * ((catalan (a - 1) : ℝ) * (catalan (m + 1 - a) : ℝ)) := by
              ring
          _ = C ^ m * ((catalan (a - 1) : ℝ) * (catalan (m + 1 - a) : ℝ)) := by rw [hpow]
      rw [hsum]
      have hcat : (∑ a ∈ Finset.Ico 1 (m + 2), (catalan (a - 1) : ℝ) * (catalan (m + 1 - a) : ℝ)) =
          (catalan (m + 1) : ℝ) := by
        have hnat := catalan_succ m
        have hsum_nat : (∑ a ∈ Finset.Ico 1 (m + 2), catalan (a - 1) * catalan (m + 1 - a)) =
            ∑ i : Fin (m + 1), catalan i * catalan (m - i) := by
          refine Finset.sum_nbij'
            (fun a => if h : a - 1 < m + 1 then ⟨a - 1, h⟩ else ⟨0, Nat.succ_pos m⟩)
            (fun i => i.1 + 1) ?_ ?_ ?_ ?_ ?_
          · intro a _; exact Finset.mem_univ _
          · intro i _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro a ha
            have ha1 := (Finset.mem_Ico.mp ha).1
            have ha2 := (Finset.mem_Ico.mp ha).2
            rw [dif_pos (by omega)]; dsimp; omega
          · intro i _; simp [Nat.add_sub_cancel, i.isLt]
          · intro a ha
            have ha1 := (Finset.mem_Ico.mp ha).1
            have ha2 := (Finset.mem_Ico.mp ha).2
            rw [dif_pos (by omega)]; dsimp; congr 2; omega
        have hcast : ((∑ a ∈ Finset.Ico 1 (m + 2), catalan (a - 1) * catalan (m + 1 - a) : ℕ) : ℝ) =
            (catalan (m + 1) : ℝ) := by
          rw [hsum_nat, ← hnat]
        simpa [Nat.cast_sum, Nat.cast_mul] using hcast
      rw [hcat]
      have : m + 2 - 1 = m + 1 := by omega
      rw [this, pow_succ']
      ring

/-- Elementary bound: `catalan m ≤ 4^m`. -/
lemma catalan_le_four_pow (m : ℕ) : catalan m ≤ 4 ^ m := by
  have h1 : catalan m ≤ Nat.centralBinom m := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.div_le_self _ _
  exact h1.trans (Nat.centralBinom_le_four_pow m)

lemma BSeq_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ BSeq C n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [BSeq_eq_catalan C (n + 1) (Nat.succ_pos n)]
    positivity

lemma BSeq_le_four_C_pow {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 1 ≤ n) :
    BSeq C n ≤ (4 * C) ^ (n - 1) := by
  rw [BSeq_eq_catalan C n hn, mul_pow]
  rw [mul_comm (4 ^ (n - 1))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast catalan_le_four_pow (n - 1)) (pow_nonneg hC _)

/-- Majorant bound from Lemma 3: `|b_n| ≤ B_n` for all `n ≥ 1`, where `C = J'(1 + k) / η^2`. -/
theorem abs_bCoeff_le_BSeq {J' k μ η : ℝ}
    (hJ' : 0 ≤ J') (hk : 0 ≤ k) (hμ : 0 < μ) (hη : 0 < η) (hη_le : η ≤ hSeq μ 1) :
    ∀ n : ℕ, 1 ≤ n → |bCoeff J' k μ n| ≤ BSeq (J' * (1 + k) / η ^ 2) n := by
  set C := J' * (1 + k) / η ^ 2
  have hC : 0 ≤ C := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp
    | m + 2 =>
      rw [bCoeff_succ_succ, BSeq_succ_succ]
      have hdenom_ge : η ^ 2 ≤ ((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2) :=
        (pow_le_pow_left₀ hη.le hη_le 2).trans (hSeq_denom_ge_sq hμ (m + 2) (by omega))
      have hdenom_pos : 0 < ((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2) :=
        (sq_pos_of_pos hη).trans_le hdenom_ge
      have hcoef : J' / (((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2)) ≤ J' / η ^ 2 :=
        div_le_div_of_nonneg_left hJ' (sq_pos_of_pos hη) hdenom_ge
      rw [abs_mul, abs_of_nonneg (div_nonneg hJ' hdenom_pos.le)]
      calc (J' / (((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2))) *
            |∑ a ∈ Finset.Ico 1 (m + 2),
              (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)|
          ≤ (J' / η ^ 2) *
            ∑ a ∈ Finset.Ico 1 (m + 2),
              |(k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)| := by
            apply mul_le_mul hcoef (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
        _ ≤ (J' / η ^ 2) *
            ∑ a ∈ Finset.Ico 1 (m + 2), (1 + k) * (BSeq C a * BSeq C (m + 2 - a)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum ?_
            intro a ha
            have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
            have ha2 : a < m + 2 := (Finset.mem_Ico.mp ha).2
            have hkh : |k * hSeq μ a - 1| ≤ 1 + k := by
              have hha0 : 0 ≤ hSeq μ a := hSeq_nonneg hμ a
              have hha1 : hSeq μ a ≤ 1 := (hSeq_lt_one μ a).le
              rw [abs_le]; constructor <;> nlinarith
            have hhc : |hSeq μ (m + 2 - a)| ≤ 1 := by
              rw [abs_of_nonneg (hSeq_nonneg hμ _)]
              exact (hSeq_lt_one μ _).le
            have hba := ih a (by omega) ha1
            have hbc := ih (m + 2 - a) (by omega) (by omega)
            rw [abs_mul, abs_mul, abs_mul]
            calc |k * hSeq μ a - 1| * |bCoeff J' k μ a| * |bCoeff J' k μ (m + 2 - a)| * |hSeq μ (m + 2 - a)|
                ≤ (1 + k) * BSeq C a * BSeq C (m + 2 - a) * 1 := by
                  have := BSeq_nonneg hC a
                  have := BSeq_nonneg hC (m + 2 - a)
                  gcongr
              _ = (1 + k) * (BSeq C a * BSeq C (m + 2 - a)) := by ring
        _ = C * ∑ a ∈ Finset.Ico 1 (m + 2), BSeq C a * BSeq C (m + 2 - a) := by
            rw [← Finset.mul_sum]; dsimp [C]; ring

theorem abs_bCoeff_le_pow {J' k μ η : ℝ}
    (hJ' : 0 ≤ J') (hk : 0 ≤ k) (hμ : 0 < μ) (hη : 0 < η) (hη_le : η ≤ hSeq μ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    |bCoeff J' k μ n| ≤ (4 * (J' * (1 + k) / η ^ 2)) ^ (n - 1) :=
  (abs_bCoeff_le_BSeq hJ' hk hμ hη hη_le n hn).trans
    (BSeq_le_four_C_pow (by positivity) hn)

/-! ## 2. Analytic wave at `-∞`: convergence, positivity, and equation (T) -/

/-- The generating function `F(z) = ∑' n, b_n z^n`. -/
noncomputable def waveSeries (J' k μ z : ℝ) : ℝ :=
  ∑' n : ℕ, bCoeff J' k μ n * z ^ n

/-- Termwise derivative `F'(z) = ∑' n, n b_n z^{n-1}`. -/
noncomputable def waveSeriesDeriv (J' k μ z : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * bCoeff J' k μ n * z ^ (n - 1)

lemma summable_waveSeries {J' k μ η z : ℝ}
    (hJ' : 0 ≤ J') (hk : 0 ≤ k) (hμ : 0 < μ) (hη : 0 < η) (hη_le : η ≤ hSeq μ 1)
    (hz : |z| ≤ 1 / (8 * (J' * (1 + k) / η ^ 2))) :
    Summable (fun n : ℕ => bCoeff J' k μ n * z ^ n) := by
  set C := J' * (1 + k) / η ^ 2
  have hgeom : Summable (fun n : ℕ => |z| * ((1 / 2 : ℝ) ^ (n - 1))) := by
    have h0 : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (h0.mul_left (2 * |z|)).of_nonneg_of_le (fun n => by positivity) ?_
    intro n
    cases n with
    | zero => simp; linarith [abs_nonneg z]
    | succ n => simp [pow_succ]; ring_nf; exact le_rfl
  refine hgeom.of_norm_bounded ?_
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have hbn : |bCoeff J' k μ (n + 1)| ≤ (4 * C) ^ n := by
      simpa [C] using abs_bCoeff_le_pow hJ' hk hμ hη hη_le (Nat.succ_pos n)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ']
    have h4Cz : 4 * C * |z| ≤ 1 / 2 := by
      have hC_pos : 0 ≤ C := by positivity
      calc 4 * C * |z| ≤ 4 * C * (1 / (8 * C)) := by gcongr
        _ ≤ 1 / 2 := by
          by_cases hC0 : C = 0
          · simp [hC0]
          · have hC' : 0 < C := lt_of_le_of_ne hC_pos (Ne.symm hC0)
            field_simp [hC'.ne']; norm_num
    calc |bCoeff J' k μ (n + 1)| * (|z| * |z| ^ n)
        ≤ (4 * C) ^ n * (|z| * |z| ^ n) := by gcongr
      _ = |z| * (4 * C * |z|) ^ n := by rw [mul_pow]; ring
      _ ≤ |z| * (1 / 2) ^ n := by
          gcongr

set_option maxHeartbeats 800000 in
/-- **Exact wave at `-∞` from Lemma 3**: for `S ∈ (0, 1)`, `J' ∈ (0, 1)`, `k ≥ 0`,
    and `μ > 0` solving `S μ = 1 - e^{-μ}`, there exists `r > 0` such that
    `f(ξ) = waveSeries J' k μ (r e^{μ ξ})` satisfies on `(-∞, 0]`:
    - `0 < f ξ` and `0 < deriv f ξ`
    - `Tendsto f atBot (𝓝 0)`
    - `HasDerivAt f (deriv f ξ) ξ`
    - exact delay ODE (T):
      `S * deriv f ξ = (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1))`. -/
theorem wave_at_neg_infty {J' k S μ : ℝ}
    (hJ'0 : 0 < J') (hk : 0 ≤ k) (hS0 : 0 < S) (hμ_pos : 0 < μ)
    (hμ_eq : S * μ = hSeq μ 1) :
    ∃ r : ℝ, 0 < r ∧
      let f : ℝ → ℝ := fun ξ => waveSeries J' k μ (r * Real.exp (μ * ξ))
      (∀ ξ ≤ 0, 0 < f ξ) ∧
      (∀ ξ ≤ 0, 0 < deriv f ξ) ∧
      Tendsto f atBot (𝓝 0) ∧
      (∀ ξ ≤ 0, HasDerivAt f (deriv f ξ) ξ) ∧
      (∀ ξ ≤ 0, S * deriv f ξ =
        (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1))) := by
  set η := hSeq μ 1
  have hη : 0 < η := hSeq_pos hμ_pos (by omega)
  set C := J' * (1 + k) / η ^ 2
  have hC : 0 < C := by positivity
  -- Pick r small enough so that 4 * C * r ≤ 1 / 4 (gives both convergence and positivity of F, F')
  set r : ℝ := 1 / (16 * C)
  have hr_pos : 0 < r := by positivity
  have h4Cr : 4 * C * r = 1 / 4 := by dsimp [r]; field_simp [hC.ne']; norm_num
  have hzr_le : ∀ ξ ≤ 0, |r * Real.exp (μ * ξ)| ≤ r := fun ξ hξ => by
    rw [abs_of_pos (mul_pos hr_pos (Real.exp_pos _))]
    have hexp_le : Real.exp (μ * ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hr_le_r0 : r ≤ 1 / (8 * C) := by
    dsimp [r]; apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hsum_F : ∀ z : ℝ, |z| ≤ r → Summable (fun n : ℕ => bCoeff J' k μ n * z ^ n) :=
    fun z hz => summable_waveSeries hJ'0.le hk hμ_pos hη le_rfl (hz.trans hr_le_r0)
  have hsum_F' : ∀ z : ℝ, |z| ≤ r → Summable (fun n : ℕ => (n : ℝ) * bCoeff J' k μ n * z ^ (n - 1)) := by
    intro z hz
    have hgeom : Summable (fun n : ℕ => ((n : ℝ) * (1 / 4 : ℝ) ^ (n - 1))) := by
      have h0 : Summable (fun n : ℕ => ((n + 1 : ℝ) * (1 / 4 : ℝ) ^ n)) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
          summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
            |>.congr fun n => by simp
        have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact (h1.add h2).congr fun n => by ring
      exact (summable_nat_add_iff 1).mp (h0.congr fun n => by simp [Nat.cast_add])
    refine hgeom.of_norm_bounded ?_
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      have hbn : |bCoeff J' k μ (n + 1)| ≤ (4 * C) ^ n := by
        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl (Nat.succ_pos n)
      have h4Cz : 4 * C * |z| ≤ 1 / 4 := by
        calc 4 * C * |z| ≤ 4 * C * r := by gcongr
          _ = 1 / 4 := h4Cr
      calc ((n + 1 : ℕ) : ℝ) * |bCoeff J' k μ (n + 1)| * |z| ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * (4 * C) ^ n * |z| ^ n := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) * (4 * C * |z|) ^ n := by rw [mul_pow]; ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * (1 / 4) ^ n := by gcongr
  -- HasDerivAt for F(z) on (-r0, r0) with r0 = 1/(8C)
  have hF_der : ∀ z : ℝ, |z| < 1 / (8 * C) →
      HasDerivAt (waveSeries J' k μ) (waveSeriesDeriv J' k μ z) z := by
    intro z hz
    set ρ := (|z| + 1 / (8 * C)) / 2
    have hρ_lt : ρ < 1 / (8 * C) := by dsimp [ρ]; linarith
    have hz_lt_ρ : |z| < ρ := by dsimp [ρ]; linarith
    have hρ_pos : 0 < ρ := (abs_nonneg z).trans_lt hz_lt_ρ
    have h4Cρ_lt : 4 * C * ρ < 1 := by
      have : 4 * C * ρ < 4 * C * (1 / (8 * C)) := by gcongr
      have h1 : 4 * C * (1 / (8 * C)) = 1 / 2 := by field_simp [hC.ne']; norm_num
      linarith
    have hu_sum : Summable (fun n : ℕ => (n : ℝ) * (4 * C) ^ (n - 1) * ρ ^ (n - 1)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) * (4 * C * ρ) ^ n) :=
        (summable_pow_mul_geometric_of_norm_lt_one (r := 4 * C * ρ) 1
          (by rw [Real.norm_of_nonneg (by positivity)]; exact h4Cρ_lt)).congr fun n => by simp
      have h2 : Summable (fun n : ℕ => (4 * C * ρ) ^ n) :=
        summable_geometric_of_lt_one (by positivity) h4Cρ_lt
      exact (summable_nat_add_iff 1).mp ((h1.add h2).congr fun n => by
        rw [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, mul_pow]; ring)
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun n x => bCoeff J' k μ n * x ^ n)
      (g' := fun n x => (n : ℝ) * bCoeff J' k μ n * x ^ (n - 1))
      (t := Metric.ball (0 : ℝ) ρ) (y₀ := 0) (y := z)
      hu_sum Metric.isOpen_ball (convex_ball 0 ρ).isPreconnected
      (fun n x _ => ((hasDerivAt_pow n x).const_mul (bCoeff J' k μ n)).congr_deriv (by ring))
      (fun n x hx => by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
        cases n with
        | zero => simp
        | succ n =>
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
          have hbn : |bCoeff J' k μ (n + 1)| ≤ (4 * C) ^ n := by
            simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl (Nat.succ_pos n)
          calc ((n + 1 : ℕ) : ℝ) * |bCoeff J' k μ (n + 1)| * |x| ^ n
              ≤ ((n + 1 : ℕ) : ℝ) * (4 * C) ^ n * ρ ^ n := by gcongr
            _ = ((n + 1 : ℕ) : ℝ) * (4 * C) ^ n * ρ ^ n := rfl)
      (by rw [Metric.mem_ball, dist_zero_right]; exact hρ_pos)
      (summable_waveSeries hJ'0.le hk hμ_pos hη le_rfl (by simp; positivity))
      (by rwa [Metric.mem_ball, dist_zero_right])
  -- Bound |F(z) - z| ≤ (1/3) z for 0 < z ≤ r
  have hF_pos : ∀ z : ℝ, 0 < z → z ≤ r → 0 < waveSeries J' k μ z := by
    intro z hz0 hzr
    have hs := hsum_F z (by rwa [abs_of_pos hz0])
    have hsplit : waveSeries J' k μ z = z + ∑' n : ℕ, bCoeff J' k μ (n + 2) * z ^ (n + 2) := by
      unfold waveSeries
      rw [hs.tsum_eq_zero_add]
      have hs1 := (summable_nat_add_iff 1).mpr hs
      rw [hs1.tsum_eq_zero_add]
      simp [add_assoc]
    rw [hsplit]
    have htail_sum : Summable (fun n : ℕ => z * (1 / 4 : ℝ) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (z * (1 / 4))).congr fun n => by rw [pow_succ']; ring
    have htail_val : ∑' n : ℕ, z * (1 / 4 : ℝ) ^ (n + 1) = z / 3 := by
      have : (fun n : ℕ => z * (1 / 4 : ℝ) ^ (n + 1)) = fun n => (z / 4) * (1 / 4 : ℝ) ^ n := by
        ext n; rw [pow_succ']; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have htail_term : ∀ n : ℕ,
        ‖bCoeff J' k μ (n + 2) * z ^ (n + 2)‖ ≤ z * (1 / 4 : ℝ) ^ (n + 1) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
      have hbn : |bCoeff J' k μ (n + 2)| ≤ (4 * C) ^ (n + 1) := by
        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl (by omega : 1 ≤ n + 2)
      have h4Cz : 4 * C * z ≤ 1 / 4 := by nlinarith
      calc |bCoeff J' k μ (n + 2)| * z ^ (n + 2)
          ≤ (4 * C) ^ (n + 1) * z ^ (n + 2) := by gcongr
        _ = z * (4 * C * z) ^ (n + 1) := by rw [mul_pow, pow_succ']; ring
        _ ≤ z * (1 / 4) ^ (n + 1) := by gcongr
    have htail_le : |∑' n : ℕ, bCoeff J' k μ (n + 2) * z ^ (n + 2)| ≤ z / 3 := by
      rw [← htail_val]
      have h1 : ‖∑' n : ℕ, bCoeff J' k μ (n + 2) * z ^ (n + 2)‖ ≤
          ∑' n : ℕ, ‖bCoeff J' k μ (n + 2) * z ^ (n + 2)‖ :=
        norm_tsum_le_tsum_norm (htail_sum.of_norm_bounded htail_term).norm
      have h2 := Summable.tsum_le_tsum htail_term
        ((summable_nat_add_iff 2).mpr hs).norm htail_sum
      exact h1.trans h2
    linarith [neg_abs_le (∑' n : ℕ, bCoeff J' k μ (n + 2) * z ^ (n + 2))]
  -- Bound |F'(z) - 1| ≤ 8/9 for 0 < z ≤ r, hence F'(z) > 0
  have hF'_pos : ∀ z : ℝ, 0 < z → z ≤ r → 0 < waveSeriesDeriv J' k μ z := by
    intro z hz0 hzr
    have hs := hsum_F' z (by rwa [abs_of_pos hz0])
    have hsplit : waveSeriesDeriv J' k μ z =
        1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1) := by
      unfold waveSeriesDeriv
      rw [hs.tsum_eq_zero_add]
      have hs1 := (summable_nat_add_iff 1).mpr hs
      rw [hs1.tsum_eq_zero_add]
      simp [add_assoc]
    rw [hsplit]
    have htail_sum : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
        (summable_pow_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) 1
          (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr fun n => by simp
      have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((h1.mul_left (1 / 4)).add (h2.mul_left (1 / 2))).congr fun n => by
        push_cast; rw [pow_succ']; ring
    have htail_val : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) = 7 / 9 := by
      have hgeom : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hsum_n : ∑' n : ℕ, (n : ℝ) * (1 / 4 : ℝ) ^ n = 4 / 9 := by
        have h := tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
        norm_num at h
        exact h
      have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
        (summable_pow_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) 1
          (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr fun n => by simp
      have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hrew : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) =
          fun n : ℕ => (1 / 4) * ((n : ℝ) * (1 / 4 : ℝ) ^ n) + (1 / 2) * (1 / 4 : ℝ) ^ n := by
        ext n; push_cast; rw [pow_succ']; ring
      rw [hrew, Summable.tsum_add (h1.mul_left _) (h2.mul_left _), tsum_mul_left, tsum_mul_left, hsum_n, hgeom]
      norm_num
    have hterm_le : ∀ n : ℕ,
        ‖((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1)‖ ≤
          ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hz0, abs_of_nonneg (Nat.cast_nonneg _)]
      have hbn : |bCoeff J' k μ (n + 2)| ≤ (4 * C) ^ (n + 1) := by
        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl (by omega : 1 ≤ n + 2)
      have h4Cz : 4 * C * z ≤ 1 / 4 := by nlinarith
      calc ((n + 2 : ℕ) : ℝ) * |bCoeff J' k μ (n + 2)| * z ^ (n + 1)
          ≤ ((n + 2 : ℕ) : ℝ) * (4 * C) ^ (n + 1) * z ^ (n + 1) := by gcongr
        _ = ((n + 2 : ℕ) : ℝ) * (4 * C * z) ^ (n + 1) := by rw [mul_pow]; ring
        _ ≤ ((n + 2 : ℕ) : ℝ) * (1 / 4) ^ (n + 1) := by gcongr
    have htail_le : |∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1)| ≤ 7 / 9 := by
      rw [← htail_val]
      have h1 : ‖∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1)‖ ≤
          ∑' n : ℕ, ‖((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1)‖ :=
        norm_tsum_le_tsum_norm (htail_sum.of_norm_bounded hterm_le).norm
      have h2 := Summable.tsum_le_tsum hterm_le
        ((summable_nat_add_iff 2).mpr hs).norm htail_sum
      exact h1.trans h2
    linarith [neg_abs_le (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1))]
  -- Now prove the exact package for f(ξ) = waveSeries J' k μ (r * exp (μ * ξ))
  refine ⟨r, hr_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    exact hF_pos _ (mul_pos hr_pos (Real.exp_pos _)) (by
      have := hzr_le ξ hξ; rwa [abs_of_pos (mul_pos hr_pos (Real.exp_pos _))] at this)
  · intro ξ hξ
    set z := r * Real.exp (μ * ξ)
    have hz_pos : 0 < z := mul_pos hr_pos (Real.exp_pos _)
    have hz_le : z ≤ r := by have := hzr_le ξ hξ; rwa [abs_of_pos hz_pos] at this
    have hz_lt : |z| < 1 / (8 * C) := by
      rw [abs_of_pos hz_pos]
      have : r < 1 / (8 * C) := by dsimp [r]; apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hlin : HasDerivAt (fun x : ℝ => r * Real.exp (μ * x)) (μ * z) ξ :=
      (((hasDerivAt_id ξ).const_mul μ).exp.const_mul r).congr_deriv (by dsimp [z]; ring)
    have hcomp := (hF_der z hz_lt).comp ξ hlin
    have hder_eq : deriv (fun x => waveSeries J' k μ (r * Real.exp (μ * x))) ξ =
        waveSeriesDeriv J' k μ z * (μ * z) := hcomp.deriv
    rw [hder_eq]
    exact mul_pos (hF'_pos z hz_pos hz_le) (mul_pos hμ_pos hz_pos)
  · -- f(ξ) → 0 as ξ → -∞ since |F(z)| ≤ 2 z
    have hF_bd : ∀ z : ℝ, 0 < z → z ≤ r → |waveSeries J' k μ z| ≤ 2 * z := by
      intro z hz0 hzr
      have hs := hsum_F z (by rwa [abs_of_pos hz0])
      have hgeom : Summable (fun n : ℕ => z * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left z
      have hval : ∑' n : ℕ, z * (1 / 2 : ℝ) ^ n = 2 * z := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      rw [← hval]
      unfold waveSeries
      rw [hs.tsum_eq_zero_add]; simp only [bCoeff_zero, zero_mul, zero_add]
      have hterm : ∀ n : ℕ, ‖bCoeff J' k μ (n + 1) * z ^ (n + 1)‖ ≤ z * (1 / 2 : ℝ) ^ n := by
        intro n
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0, pow_succ']
        have hbn : |bCoeff J' k μ (n + 1)| ≤ (4 * C) ^ n := by
          simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl (Nat.succ_pos n)
        have h4Cz : 4 * C * z ≤ 1 / 2 := by nlinarith
        calc |bCoeff J' k μ (n + 1)| * (z * z ^ n)
            ≤ (4 * C) ^ n * (z * z ^ n) := by gcongr
          _ = z * (4 * C * z) ^ n := by rw [mul_pow]; ring
          _ ≤ z * (1 / 2) ^ n := by gcongr
      have h1 : ‖∑' n : ℕ, bCoeff J' k μ (n + 1) * z ^ (n + 1)‖ ≤
          ∑' n : ℕ, ‖bCoeff J' k μ (n + 1) * z ^ (n + 1)‖ :=
        norm_tsum_le_tsum_norm (hgeom.of_norm_bounded hterm).norm
      have h2 := Summable.tsum_le_tsum hterm ((summable_nat_add_iff 1).mpr hs).norm hgeom
      exact h1.trans h2
    have hz_bot : Tendsto (fun ξ : ℝ => 2 * (r * Real.exp (μ * ξ))) atBot (𝓝 0) := by
      have hmul : Tendsto (fun ξ : ℝ => μ * ξ) atBot atBot :=
        Tendsto.const_mul_atBot hμ_pos tendsto_id
      have h1 := (Real.tendsto_exp_atBot.comp hmul).const_mul (2 * r)
      simpa [Function.comp] using h1.congr fun ξ => by dsimp [Function.comp]; ring
    refine squeeze_zero_norm' ?_ hz_bot
    filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
    have hz_pos : 0 < r * Real.exp (μ * ξ) := mul_pos hr_pos (Real.exp_pos _)
    have hz_le : r * Real.exp (μ * ξ) ≤ r := by
      have := hzr_le ξ hξ; rwa [abs_of_pos hz_pos] at this
    exact hF_bd _ hz_pos hz_le
  · intro ξ hξ
    set z := r * Real.exp (μ * ξ)
    have hz_pos : 0 < z := mul_pos hr_pos (Real.exp_pos _)
    have hz_lt : |z| < 1 / (8 * C) := by
      rw [abs_of_pos hz_pos]
      have hz_le : z ≤ r := by have := hzr_le ξ hξ; rwa [abs_of_pos hz_pos] at this
      have : r < 1 / (8 * C) := by dsimp [r]; apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hlin : HasDerivAt (fun x : ℝ => r * Real.exp (μ * x)) (μ * z) ξ :=
      (((hasDerivAt_id ξ).const_mul μ).exp.const_mul r).congr_deriv (by dsimp [z]; ring)
    have hcomp : HasDerivAt (fun x : ℝ => waveSeries J' k μ (r * Real.exp (μ * x)))
        (waveSeriesDeriv J' k μ z * (μ * z)) ξ :=
      HasDerivAt.comp (h₂ := waveSeries J' k μ) (h := fun x : ℝ => r * Real.exp (μ * x))
        ξ (hF_der z hz_lt) hlin
    exact hcomp.deriv ▸ hcomp
  · -- Exact Cauchy-product verification of equation (T)
    intro ξ hξ
    set z := r * Real.exp (μ * ξ)
    have hz_pos : 0 < z := mul_pos hr_pos (Real.exp_pos _)
    have hz_le : z ≤ r := by have := hzr_le ξ hξ; rwa [abs_of_pos hz_pos] at this
    have hz_lt : |z| < 1 / (8 * C) := by
      rw [abs_of_pos hz_pos]
      have : r < 1 / (8 * C) := by dsimp [r]; apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hlin : HasDerivAt (fun x : ℝ => r * Real.exp (μ * x)) (μ * z) ξ :=
      (((hasDerivAt_id ξ).const_mul μ).exp.const_mul r).congr_deriv (by dsimp [z]; ring)
    have hcomp : HasDerivAt (fun x : ℝ => waveSeries J' k μ (r * Real.exp (μ * x)))
        (waveSeriesDeriv J' k μ z * (μ * z)) ξ :=
      HasDerivAt.comp (h₂ := waveSeries J' k μ) (h := fun x : ℝ => r * Real.exp (μ * x))
        ξ (hF_der z hz_lt) hlin
    have hder_eq : deriv (fun x : ℝ => waveSeries J' k μ (r * Real.exp (μ * x))) ξ =
        waveSeriesDeriv J' k μ z * (μ * z) := hcomp.deriv
    rw [hder_eq]
    -- Write f(ξ - 1) = ∑' n, b_n e^{-n μ} z^n
    have hz_m1 : r * Real.exp (μ * (ξ - 1)) = Real.exp (-μ) * z := by
      dsimp [z]; rw [show μ * (ξ - 1) = -μ + μ * ξ by ring, Real.exp_add]; ring
    have hs_f := hsum_F z (by rwa [abs_of_pos hz_pos])
    have hs_fm1 : Summable (fun n : ℕ => bCoeff J' k μ n * (Real.exp (-μ) * z) ^ n) :=
      hsum_F (Real.exp (-μ) * z) (by
        rw [abs_of_pos (mul_pos (Real.exp_pos _) hz_pos)]
        have h1 : Real.exp (-μ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith : -μ ≤ 0)
        calc Real.exp (-μ) * z ≤ 1 * z := mul_le_mul_of_nonneg_right h1 hz_pos.le
          _ = z := one_mul z
          _ ≤ r := hz_le)
    have hs_d : Summable (fun n : ℕ => bCoeff J' k μ n * hSeq μ n * z ^ n) := by
      refine (hs_f.sub hs_fm1).congr fun n => ?_
      have he : Real.exp (-μ) ^ n = Real.exp (-(n : ℝ) * μ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      unfold hSeq
      rw [mul_pow (Real.exp (-μ)) z n, he]
      ring
    have hs_q : Summable (fun n : ℕ => bCoeff J' k μ n * (1 - k * hSeq μ n) * z ^ n) := by
      refine (hs_f.sub (hs_d.mul_left k)).congr fun n => by ring
    have hs_f_norm : Summable (fun n : ℕ => ‖bCoeff J' k μ n * z ^ n‖) := hs_f.norm
    have hs_d_norm : Summable (fun n : ℕ => ‖bCoeff J' k μ n * hSeq μ n * z ^ n‖) := hs_d.norm
    have hs_q_norm : Summable (fun n : ℕ => ‖bCoeff J' k μ n * (1 - k * hSeq μ n) * z ^ n‖) := hs_q.norm
    have hq_eq : (1 - k) * waveSeries J' k μ z + k * waveSeries J' k μ (r * Real.exp (μ * (ξ - 1))) =
        ∑' n : ℕ, bCoeff J' k μ n * (1 - k * hSeq μ n) * z ^ n := by
      rw [hz_m1]; unfold waveSeries
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_add (hs_f.mul_left (1 - k)) (hs_fm1.mul_left k)]
      congr 1; ext n
      have he : Real.exp (-μ) ^ n = Real.exp (-(n : ℝ) * μ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      unfold hSeq; rw [mul_pow (Real.exp (-μ)) z n, he]; ring
    have hd_eq : waveSeries J' k μ z - waveSeries J' k μ (r * Real.exp (μ * (ξ - 1))) =
        ∑' n : ℕ, bCoeff J' k μ n * hSeq μ n * z ^ n := by
      rw [hz_m1]; unfold waveSeries
      rw [← Summable.tsum_sub hs_f hs_fm1]
      congr 1; ext n
      have he : Real.exp (-μ) ^ n = Real.exp (-(n : ℝ) * μ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      unfold hSeq; rw [mul_pow (Real.exp (-μ)) z n, he]; ring
    -- Cauchy product of q and d
    have hcauchy : (∑' n : ℕ, bCoeff J' k μ n * (1 - k * hSeq μ n) * z ^ n) *
        (∑' n : ℕ, bCoeff J' k μ n * hSeq μ n * z ^ n) =
        ∑' n : ℕ, (∑ a ∈ Finset.range (n + 1),
          bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (n - a) * hSeq μ (n - a)) * z ^ n := by
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs_q_norm hs_d_norm]
      congr 1; ext n
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro a ha
      have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hpow : z ^ a * z ^ (n - a) = z ^ n := by rw [← pow_add]; congr 1; omega
      calc bCoeff J' k μ a * (1 - k * hSeq μ a) * z ^ a *
            (bCoeff J' k μ (n - a) * hSeq μ (n - a) * z ^ (n - a))
          = bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (n - a) * hSeq μ (n - a) *
            (z ^ a * z ^ (n - a)) := by ring
        _ = _ := by rw [hpow]
    -- LHS = ∑' n, S * n * μ * b_n * z^n
    have hlhs_eq : S * (waveSeriesDeriv J' k μ z * (μ * z)) =
        ∑' n : ℕ, (S * ((n : ℝ) * μ) * bCoeff J' k μ n) * z ^ n := by
      unfold waveSeriesDeriv
      rw [mul_comm (∑' n : ℕ, (n : ℝ) * bCoeff J' k μ n * z ^ (n - 1)) _, ← mul_assoc]
      rw [← tsum_mul_left]
      congr 1; ext n
      cases n with
      | zero => simp
      | succ n => simp [pow_succ']; ring
    have hs_lhs : Summable (fun n : ℕ => (S * ((n : ℝ) * μ) * bCoeff J' k μ n) * z ^ n) := by
      refine ((hsum_F' z (by rwa [abs_of_pos hz_pos])).mul_left (S * μ * z)).congr fun n => ?_
      cases n with
      | zero => simp
      | succ n => simp [pow_succ']; ring
    have hs_prod : Summable (fun n : ℕ => (∑ a ∈ Finset.range (n + 1),
        bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (n - a) * hSeq μ (n - a)) * z ^ n) := by
      have hgeom : Summable (fun n : ℕ => ((1 + k) * (n + 1 : ℝ) * (1 / 4 : ℝ) ^ (n - 2)) * z ^ 2) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
          (summable_pow_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) 1
            (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr fun n => by simp
        have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        refine (summable_nat_add_iff 2).mp ?_
        exact (((h1.add (h2.mul_left 3)).mul_left ((1 + k) * z ^ 2))).congr fun n => by
          push_cast; simp; ring
      refine hgeom.of_norm_bounded ?_
      intro n
      cases n with
      | zero => simp; positivity
      | succ n =>
        cases n with
        | zero => simp [Finset.sum_range_succ]; positivity
        | succ m =>
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
          have hsum_le : |∑ a ∈ Finset.range (m + 3),
              bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)| ≤
              (1 + k) * (m + 3 : ℝ) * (4 * C) ^ m := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ a ∈ Finset.range (m + 3),
                  |bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)|
                ≤ ∑ _a ∈ Finset.range (m + 3), (1 + k) * (4 * C) ^ m := by
                  refine Finset.sum_le_sum fun a ha => ?_
                  have ha_le : a ≤ m + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                  by_cases ha0 : a = 0
                  · subst ha0; simp; positivity
                  · by_cases ham : a = m + 2
                    · subst ham; simp [hSeq_zero]; positivity
                    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
                      have hc1 : 1 ≤ m + 2 - a := by omega
                      have hba : |bCoeff J' k μ a| ≤ (4 * C) ^ (a - 1) := by
                        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl ha1
                      have hbc : |bCoeff J' k μ (m + 2 - a)| ≤ (4 * C) ^ (m + 2 - a - 1) := by
                        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl hc1
                      have hkh : |1 - k * hSeq μ a| ≤ 1 + k := by
                        have h0 := hSeq_nonneg hμ_pos a
                        have h1 := (hSeq_lt_one μ a).le
                        rw [abs_le]; constructor <;> nlinarith
                      have hhc : |hSeq μ (m + 2 - a)| ≤ 1 := by
                        rw [abs_of_nonneg (hSeq_nonneg hμ_pos _)]; exact (hSeq_lt_one μ _).le
                      rw [abs_mul, abs_mul, abs_mul]
                      have hpow : (4 * C) ^ (a - 1) * (4 * C) ^ (m + 2 - a - 1) = (4 * C) ^ m := by
                        rw [← pow_add]; congr 1; omega
                      calc |bCoeff J' k μ a| * |1 - k * hSeq μ a| *
                            |bCoeff J' k μ (m + 2 - a)| * |hSeq μ (m + 2 - a)|
                          ≤ (4 * C) ^ (a - 1) * (1 + k) * (4 * C) ^ (m + 2 - a - 1) * 1 := by gcongr
                        _ = (1 + k) * ((4 * C) ^ (a - 1) * (4 * C) ^ (m + 2 - a - 1)) := by ring
                        _ = (1 + k) * (4 * C) ^ m := by rw [hpow]
              _ = (1 + k) * (m + 3 : ℝ) * (4 * C) ^ m := by
                  simp [Finset.sum_const, Finset.card_range]; push_cast; ring
          have h4Cz : 4 * C * z ≤ 1 / 4 := by nlinarith
          calc |∑ a ∈ Finset.range (m + 3),
                bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)| *
                z ^ (m + 2)
              ≤ (1 + k) * (m + 3 : ℝ) * (4 * C) ^ m * z ^ (m + 2) := by gcongr
            _ = (1 + k) * (m + 3 : ℝ) * (4 * C * z) ^ m * z ^ 2 := by
                rw [mul_pow, show z ^ (m + 2) = z ^ m * z ^ 2 by rw [← pow_add]]; ring
            _ ≤ (1 + k) * (m + 3 : ℝ) * (1 / 4) ^ m * z ^ 2 := by gcongr
            _ = (1 + k) * (((m + 2 : ℕ) : ℝ) + 1) * (1 / 4 : ℝ) ^ (m + 2 - 2) * z ^ 2 := by
                have hsub : m + 2 - 2 = m := by omega
                rw [hsub]; push_cast; ring
    rw [hq_eq, hd_eq, hlhs_eq]
    have hrhs_eq : (1 - J' * ∑' n : ℕ, bCoeff J' k μ n * (1 - k * hSeq μ n) * z ^ n) *
        ∑' n : ℕ, bCoeff J' k μ n * hSeq μ n * z ^ n =
        ∑' n : ℕ, (bCoeff J' k μ n * hSeq μ n - J' * ∑ a ∈ Finset.range (n + 1),
          bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (n - a) * hSeq μ (n - a)) * z ^ n := by
      rw [sub_mul, one_mul, mul_assoc, hcauchy, ← tsum_mul_left,
        ← Summable.tsum_sub hs_d (hs_prod.mul_left J')]
      congr 1; ext n; ring
    rw [hrhs_eq]
    -- Term-by-term equality using the recurrence for bCoeff!
    congr 1; ext n
    congr 1
    match n with
    | 0 => simp
    | 1 =>
      simp only [Nat.cast_one, one_mul, bCoeff_one, mul_one, Finset.sum_range_succ,
        Finset.sum_range_zero, bCoeff_zero, zero_mul, hSeq_zero, mul_zero, add_zero, zero_add,
        Nat.sub_self, hμ_eq]
      ring
    | m + 2 =>
      have hsub_eq : S * (((m + 2 : ℕ) : ℝ) * μ) * bCoeff J' k μ (m + 2) -
          bCoeff J' k μ (m + 2) * hSeq μ (m + 2) =
          (((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2)) * bCoeff J' k μ (m + 2) := by
        rw [← S_mul_n_mu_sub hμ_eq (m + 2)]; ring
      have hrec := bCoeff_succ_succ J' k μ m
      have hden_ne : ((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2) ≠ 0 :=
        (hSeq_denom_pos hμ_pos (by omega)).ne'
      have hmul : (((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2)) * bCoeff J' k μ (m + 2) =
          J' * ∑ a ∈ Finset.Ico 1 (m + 2),
            (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a) := by
        rw [hrec]; field_simp [hden_ne]
      have hsum_eq : (∑ a ∈ Finset.range (m + 2 + 1),
          bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)) =
          ∑ a ∈ Finset.Ico 1 (m + 2),
            bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a) := by
        rw [Finset.sum_range_succ, Nat.sub_self, hSeq_zero, mul_zero, add_zero]
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < m + 2)]
        simp
      rw [hsum_eq]
      have hneg : -(∑ a ∈ Finset.Ico 1 (m + 2),
          bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)) =
          ∑ a ∈ Finset.Ico 1 (m + 2),
            (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [← hneg] at hmul
      linarith

/-! ## 3. Continuation & qualitative arguments of Lemma 3 -/

/-- No first zero of `d(ξ) = f(ξ) - f(ξ - 1)` while `f < 1`. -/
theorem no_first_zero_d {J' k S T : ℝ} {f : ℝ → ℝ}
    (hJ'0 : 0 < J') (hJ'1 : J' < 1) (hk : 0 ≤ k) (hS : 0 < S)
    (hcont : ContinuousOn f (Iic T))
    (hder : ∀ ξ ≤ T, HasDerivAt f (deriv f ξ) ξ)
    (hode : ∀ ξ ≤ T, S * deriv f ξ =
      (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1)))
    (hf_lt1 : ∀ ξ ≤ T, f ξ < 1)
    (hf_pos : ∀ ξ ≤ 0, 0 < f ξ)
    (hd_pos_init : ∀ ξ ≤ 0, 0 < f ξ - f (ξ - 1)) :
    ∀ ξ ≤ T, 0 < f ξ - f (ξ - 1) ∧ 0 < deriv f ξ := by
  set d : ℝ → ℝ := fun ξ => f ξ - f (ξ - 1)
  have hstep : ∀ ξ ≤ T, 0 < d ξ := by
    by_contra h
    push Not at h
    set Z : Set ℝ := {ξ ∈ Icc 0 T | d ξ ≤ 0}
    have hZ_ne : Z.Nonempty := by
      obtain ⟨ξ, hξT, hξd⟩ := h
      have hξ0 : 0 ≤ ξ := by
        by_contra hlt; push Not at hlt; linarith [hd_pos_init ξ hlt.le]
      exact ⟨ξ, ⟨hξ0, hξT⟩, hξd⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun ξ hξ => hξ.1.1⟩
    have hd_cont : ContinuousOn d (Icc 0 T) := by
      refine (hcont.mono (fun x (hx : x ∈ Icc 0 T) => hx.2)).sub ?_
      exact hcont.comp (continuous_id.sub (continuous_const (y := (1 : ℝ)))).continuousOn
        (fun x (hx : x ∈ Icc 0 T) => show x - 1 ≤ T by linarith [hx.2])
    have hZ_closed : IsClosed Z := by
      have : Z = Icc 0 T ∩ d ⁻¹' Iic 0 := by ext x; simp [Z]
      rw [this]
      exact hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set ξ₀ := sInf Z
    have hξ₀_mem : ξ₀ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have hξ₀_pos : 0 < ξ₀ := by
      by_contra hle; push Not at hle
      have : ξ₀ = 0 := le_antisymm hle hξ₀_mem.1.1
      rw [this] at hξ₀_mem
      linarith [hd_pos_init 0 le_rfl, hξ₀_mem.2]
    have hd_pos_before : ∀ τ < ξ₀, 0 < d τ := by
      intro τ hτ
      by_cases hτ0 : τ ≤ 0
      · exact hd_pos_init τ hτ0
      · push Not at hτ0
        by_contra hle; push Not at hle
        have hmem : τ ∈ Z := ⟨⟨hτ0.le, hτ.le.trans hξ₀_mem.1.2⟩, hle⟩
        linarith [csInf_le hZ_bdd hmem]
    have hf'_pos_before : ∀ τ < ξ₀, 0 < deriv f τ := by
      intro τ hτ
      have hτT : τ ≤ T := hτ.le.trans hξ₀_mem.1.2
      have hq : 0 < 1 - J' * ((1 - k) * f τ + k * f (τ - 1)) := by
        have h1 : (1 - k) * f τ + k * f (τ - 1) = f τ - k * d τ := by dsimp [d]; ring
        rw [h1]
        have hkd : 0 ≤ k * d τ := mul_nonneg hk (hd_pos_before τ hτ).le
        have := hf_lt1 τ hτT
        nlinarith
      have h := hode τ hτT
      have hprod : 0 < S * deriv f τ := by rw [h]; exact mul_pos hq (hd_pos_before τ hτ)
      exact pos_of_mul_pos_right hprod hS.le
    -- By strict monotonicity on [ξ₀ - 1, ξ₀], f(ξ₀ - 1) < f(ξ₀), contradicting d(ξ₀) ≤ 0!
    have hstrict : StrictMonoOn f (Icc (ξ₀ - 1) ξ₀) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := deriv f)
        (convex_Icc (ξ₀ - 1) ξ₀) (hcont.mono (fun x hx => hx.2.trans hξ₀_mem.1.2))
        (fun x hx => (hder x ((interior_subset hx).2.trans hξ₀_mem.1.2)).hasDerivWithinAt)
        (fun x hx => hf'_pos_before x (by
          have hx' : x ∈ Ioo (ξ₀ - 1) ξ₀ := by simpa [interior_Icc] using hx
          exact hx'.2))
    have hlt : f (ξ₀ - 1) < f ξ₀ := hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith [hξ₀_mem.2]
  intro ξ hξ
  refine ⟨hstep ξ hξ, ?_⟩
  have hq : 0 < 1 - J' * ((1 - k) * f ξ + k * f (ξ - 1)) := by
    have h1 : (1 - k) * f ξ + k * f (ξ - 1) = f ξ - k * d ξ := by dsimp [d]; ring
    rw [h1]
    have hkd : 0 ≤ k * d ξ := mul_nonneg hk (hstep ξ hξ).le
    have := hf_lt1 ξ hξ
    nlinarith
  have hprod : 0 < S * deriv f ξ := by rw [hode ξ hξ]; exact mul_pos hq (hstep ξ hξ)
  exact pos_of_mul_pos_right hprod hS.le

/-- Key contradiction from Lemma 3 (used both for `B` open and `1 - J' ∈ A`):
    if `f` solves (T) on `ℝ` with `f < L`, `d > 0`, `d → 0`, then `1 - J' * L < S`. -/
theorem no_supercritical_limit {J' k S L : ℝ} {f : ℝ → ℝ}
    (hJ'0 : 0 < J') (hk : 0 ≤ k) (hS : 0 < S)
    (hder : ∀ ξ, HasDerivAt f (deriv f ξ) ξ)
    (hode : ∀ ξ, S * deriv f ξ =
      (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1)))
    (hf_lt_L : ∀ ξ, f ξ < L)
    (hd_pos : ∀ ξ, 0 < f ξ - f (ξ - 1))
    (hd_top : Tendsto (fun ξ => f ξ - f (ξ - 1)) atTop (𝓝 0)) :
    1 - J' * L < S := by
  by_contra hge
  push Not at hge
  set d : ℝ → ℝ := fun ξ => f ξ - f (ξ - 1)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun ξ => (hder ξ).continuousAt
  have hd_cont : Continuous d := hf_cont.sub (hf_cont.comp (continuous_id.sub continuous_const))
  have hderiv_cont : Continuous (deriv f) := by
    have hfun : deriv f = fun ξ =>
        ((1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * d ξ) / S := by
      ext ξ; rw [eq_div_iff hS.ne', mul_comm]; exact hode ξ
    rw [hfun]
    exact ((continuous_const.sub (continuous_const.mul
      ((continuous_const.mul hf_cont).add
        (continuous_const.mul (hf_cont.comp (continuous_id.sub continuous_const)))))).mul hd_cont).div_const S
  -- q / S > 1 everywhere
  have hqS_gt1 : ∀ ξ, 1 < (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) / S := by
    intro ξ
    rw [one_lt_div hS]
    have h1 : (1 - k) * f ξ + k * f (ξ - 1) = f ξ - k * d ξ := by dsimp [d]; ring
    rw [h1]
    have hkd : 0 ≤ k * d ξ := mul_nonneg hk (hd_pos ξ).le
    have := hf_lt_L ξ
    nlinarith
  -- m = min of d on [0, 1] is > 0
  obtain ⟨ξm, hξm_mem, hξm_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hd_cont.continuousOn
  set m := d ξm
  have hm_pos : 0 < m := hd_pos ξm
  -- Claim: d(ξ) > m / 2 for all ξ ≥ 0
  have hd_ge_half : ∀ ξ, 0 ≤ ξ → m / 2 < d ξ := by
    by_contra h
    push Not at h
    set Z : Set ℝ := {ξ | 1 ≤ ξ ∧ d ξ ≤ m / 2}
    have hZ_ne : Z.Nonempty := by
      obtain ⟨ξ, hξ0, hξle⟩ := h
      have hξ1 : 1 ≤ ξ := by
        by_contra hlt; push Not at hlt
        have hmin : m ≤ d ξ := hξm_min ⟨hξ0, hlt.le⟩
        linarith
      exact ⟨ξ, hξ1, hξle⟩
    have hZ_bdd : BddBelow Z := ⟨1, fun ξ hξ => hξ.1⟩
    have hZ_closed : IsClosed Z := isClosed_Ici.inter (isClosed_Iic.preimage hd_cont)
    set ξ₁ := sInf Z
    have hξ₁_mem : ξ₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have hξ₁_gt1 : 1 < ξ₁ := by
      by_contra hle; push Not at hle
      have : ξ₁ = 1 := le_antisymm hle hξ₁_mem.1
      rw [this] at hξ₁_mem
      have hmin : m ≤ d 1 := hξm_min ⟨by norm_num, le_rfl⟩
      linarith [hξ₁_mem.2]
    have hd_gt_before : ∀ τ, 0 ≤ τ → τ < ξ₁ → m / 2 < d τ := by
      intro τ hτ0 hτ1
      by_cases h1 : τ ≤ 1
      · have hmin : m ≤ d τ := hξm_min ⟨hτ0, h1⟩
        linarith
      · push Not at h1
        by_contra hle; push Not at hle
        linarith [csInf_le hZ_bdd ⟨h1.le, hle⟩]
    -- d(ξ₁) = ∫_{ξ₁ - 1}^{ξ₁} (q / S) d > ∫_{ξ₁ - 1}^{ξ₁} (m / 2) = m / 2
    have hftc : d ξ₁ = ∫ τ in (ξ₁ - 1)..ξ₁, deriv f τ := by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hder τ)
        (hderiv_cont.intervalIntegrable (μ := volume) _ _)
    have hd_ge_half_eq : d ξ₁ = m / 2 := by
      refine le_antisymm hξ₁_mem.2 ?_
      have hseq : Tendsto (fun n : ℕ => d (ξ₁ - 1 / ((n : ℝ) + 2))) atTop (𝓝 (d ξ₁)) := by
        have harg : Tendsto (fun n : ℕ => ξ₁ - 1 / ((n : ℝ) + 2)) atTop (𝓝 ξ₁) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
              simp [Nat.cast_add, add_assoc]; norm_num
          simpa using tendsto_const_nhds.sub h0
        exact hd_cont.continuousAt.tendsto.comp harg
      exact ge_of_tendsto' hseq fun n => by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        exact (hd_gt_before _ (by linarith) (by linarith)).le
    have hgt : m / 2 < ∫ τ in (ξ₁ - 1)..ξ₁, deriv f τ := by
      have h1 : m / 2 = ∫ _ in (ξ₁ - 1)..ξ₁, (m / 2) := by simp
      rw [h1]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith : ξ₁ - 1 < ξ₁) continuousOn_const hderiv_cont.continuousOn ?_ ?_
      · intro τ hτ
        have hderiv_eq : deriv f τ = ((1 - J' * ((1 - k) * f τ + k * f (τ - 1))) / S) * d τ := by
          have := hode τ; rw [div_mul_eq_mul_div, eq_div_iff hS.ne']; linarith
        rw [hderiv_eq]
        have hge_d : m / 2 ≤ d τ := by
          by_cases heq : τ = ξ₁
          · rw [heq, hd_ge_half_eq]
          · exact (hd_gt_before τ (by linarith [hτ.1]) (lt_of_le_of_ne hτ.2 heq)).le
        have := (hqS_gt1 τ).le
        nlinarith
      · refine ⟨ξ₁ - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hderiv_eq : deriv f (ξ₁ - 1 / 2) =
            ((1 - J' * ((1 - k) * f (ξ₁ - 1 / 2) + k * f (ξ₁ - 1 / 2 - 1))) / S) *
              d (ξ₁ - 1 / 2) := by
          have := hode (ξ₁ - 1 / 2)
          rw [div_mul_eq_mul_div, eq_div_iff hS.ne']
          linarith
        rw [hderiv_eq]
        have hd_in : m / 2 < d (ξ₁ - 1 / 2) := hd_gt_before _ (by linarith) (by linarith)
        nlinarith [hqS_gt1 (ξ₁ - 1 / 2)]
    linarith [hξ₁_mem.2]
  have hlim_ge : m / 2 ≤ 0 := ge_of_tendsto hd_top (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ using (hd_ge_half ξ hξ).le)
  linarith

/-- Trapping estimate from Lemma 3:
    if `D ≤ lam * (D + η₁)` with `0 ≤ lam < 1`, then `D ≤ lam * η₁ / (1 - lam)`. -/
lemma trapping_estimate {D lam η₁ : ℝ} (hlam : lam < 1) (h : D ≤ lam * (D + η₁)) :
    D ≤ lam * η₁ / (1 - lam) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - lam)]
  linarith

/-- Connectedness step from Lemma 3:
    if `A` and `B` are disjoint, nonempty, relatively open subsets of `[a, b)`,
    with `a ∈ A`, then `[a, b) \ (A ∪ B)` is nonempty and does not contain `a`. -/
theorem connectedness_step {a b : ℝ} {A B : Set ℝ}
    (hA_sub : A ⊆ Ico a b) (hB_sub : B ⊆ Ico a b)
    (hdisj : Disjoint A B)
    (hA_open : IsOpen (Subtype.val ⁻¹' A : Set (Ico a b)))
    (hB_open : IsOpen (Subtype.val ⁻¹' B : Set (Ico a b)))
    (ha_mem : a ∈ A) (hB_ne : B.Nonempty) :
    ∃ S ∈ Ico a b, S ∉ A ∧ S ∉ B ∧ S ≠ a := by
  by_contra hall
  push Not at hall
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hA_open
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hB_open
  have hcov : Ico a b ⊆ U ∪ V := by
    intro x hx
    by_cases hA : x ∈ A
    · left
      have : (⟨x, hx⟩ : Ico a b) ∈ Subtype.val ⁻¹' U := by rwa [hU_eq]
      exact this
    · by_cases hB : x ∈ B
      · right
        have : (⟨x, hx⟩ : Ico a b) ∈ Subtype.val ⁻¹' V := by rwa [hV_eq]
        exact this
      · exfalso; exact hA (hall x hx hA hB ▸ ha_mem)
  have hconn : IsConnected (Ico a b) := isConnected_Ico (by
    obtain ⟨x, hx⟩ := hB_ne; exact (hB_sub hx).1.trans_lt (hB_sub hx).2)
  have hAU : (Ico a b ∩ U).Nonempty := ⟨a, hA_sub ha_mem, by
    have : (⟨a, hA_sub ha_mem⟩ : Ico a b) ∈ Subtype.val ⁻¹' U := by rwa [hU_eq]
    exact this⟩
  have hBV : (Ico a b ∩ V).Nonempty := by
    obtain ⟨y, hy⟩ := hB_ne
    refine ⟨y, hB_sub hy, ?_⟩
    have : (⟨y, hB_sub hy⟩ : Ico a b) ∈ Subtype.val ⁻¹' V := by rwa [hV_eq]
    exact this
  obtain ⟨x, hx, hxU, hxV⟩ := hconn.isPreconnected U V hU_open hV_open hcov hAU hBV
  have hxA : x ∈ A := by
    have : (⟨x, hx⟩ : Ico a b) ∈ Subtype.val ⁻¹' A := by rw [← hU_eq]; exact hxU
    exact this
  have hxB : x ∈ B := by
    have : (⟨x, hx⟩ : Ico a b) ∈ Subtype.val ⁻¹' B := by rw [← hV_eq]; exact hxV
    exact this
  exact Set.disjoint_left.mp hdisj hxA hxB

/-- Quantitative upper bound on `μ` near `S = 1`:
    for `h = 1 - S ∈ (0, 1/4)`, if `S * μ = 1 - e^{-μ}` with `μ > 0`, then `μ < 3 * h`
    and `S * μ < 4 * h`. -/
lemma mu_lt_three_h {S μ : ℝ} (hS0 : 0 < S) (hμ_pos : 0 < μ)
    (hh_pos : 0 < 1 - S) (hh_lt : 1 - S < 1 / 4) (hμ_eq : S * μ = 1 - Real.exp (-μ)) :
    μ < 3 * (1 - S) := by
  set h := 1 - S
  have hS_eq : S = 1 - h := by dsimp [h]; ring
  -- Lower bound: e^{-x} ≤ 1 - x + x^2/2 for x ≥ 0 (so 1 - e^{-x} ≥ x - x^2/2)
  -- At x = 3h: 1 - e^{-3h} ≤ ? Wait, we want φ(3h) = 1 - e^{-3h} - S*(3h) < 0!
  -- Using e^{-x} ≥ 1 - x + x^2/2 - x^3/6 for x ≥ 0!
  have hexp_ge : ∀ x : ℝ, 0 ≤ x → 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
    intro x hx
    set ψ : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
    have hψ_der : ∀ t : ℝ, HasDerivAt ψ (-Real.exp (-t) + 1 - t + t ^ 2 / 2) t := fun t => by
      unfold ψ
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6) (-1 + t - t ^ 2 / 2) t := by
        have hp2 := ((hasDerivAt_pow 2 t).div_const 2)
        have hp3 := ((hasDerivAt_pow 3 t).div_const 6)
        exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add hp2).sub hp3
          |>.congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hψ1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ -Real.exp (-t) + 1 - t + t ^ 2 / 2 := by
      intro t ht
      set ψ1 : ℝ → ℝ := fun s => -Real.exp (-s) + 1 - s + s ^ 2 / 2
      have hψ1_der : ∀ s : ℝ, HasDerivAt ψ1 (Real.exp (-s) - 1 + s) s := fun s => by
        unfold ψ1
        have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
          (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        have hp2 := (hasDerivAt_pow 2 s).div_const 2
        exact (((h1.neg.add_const 1).sub (hasDerivAt_id s)).add hp2).congr_deriv (by ring)
      have hmono : MonotoneOn ψ1 (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => Real.exp (-s) - 1 + s)
          (convex_Ici 0)
          (fun s _ => (hψ1_der s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ1_der s).hasDerivWithinAt)
          (fun s _ => by linarith [Real.add_one_le_exp (-s)])
      have h0 : ψ1 0 = 0 := by simp [ψ1]
      exact h0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
    have hmono : MonotoneOn ψ (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -Real.exp (-t) + 1 - t + t ^ 2 / 2)
        (convex_Ici 0)
        (fun t _ => (hψ_der t).continuousAt.continuousWithinAt)
        (fun t _ => (hψ_der t).hasDerivWithinAt)
        (fun t ht => hψ1_nn t (le_of_lt (by simpa [interior_Ici] using ht)))
    have h0 : ψ 0 = 0 := by simp [ψ]
    have := h0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
    unfold ψ at this; linarith
  -- At x = 3h: S*(3h) = 3h - 3h^2, while 1 - e^{-3h} ≤ 3h - 9h^2/2 + 9h^3/2 < 3h - 3h^2 (since h < 1/3)
  have h3h_neg : 1 - Real.exp (-(3 * h)) < S * (3 * h) := by
    have := hexp_ge (3 * h) (by linarith)
    rw [hS_eq]
    nlinarith [sq_pos_of_pos hh_pos]
  -- If μ ≥ 3h, by strict concavity of φ(x) = 1 - e^{-x} - S*x with φ(0)=0 and φ(3h)<0, we get φ(μ)<0
  by_contra hge
  push Not at hge
  set φ : ℝ → ℝ := fun x => 1 - Real.exp (-x) - S * x
  have hφ_der : ∀ x : ℝ, HasDerivAt φ (Real.exp (-x) - S) x := fun x => by
    unfold φ
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    exact ((h1.const_sub 1).sub ((hasDerivAt_id x).const_mul S)).congr_deriv (by ring)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ_der x).continuousAt
  have hd_anti : StrictAnti (fun x => Real.exp (-x) - S) := fun x y hxy => by
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ (fun x => Real.exp (-x) - S)
    (by linarith : (0 : ℝ) < 3 * h) hφ_cont.continuousOn (fun x _ => hφ_der x)
  have hφ_0 : φ 0 = 0 := by simp [φ]
  have hφ_3h : φ (3 * h) < 0 := by unfold φ; linarith
  have hslope_neg : Real.exp (-ξ) - S < 0 := by
    rw [hξ_eq, hφ_0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hφ_3h (by linarith)
  have hd_3h_neg : Real.exp (-(3 * h)) - S < 0 := (hd_anti hξ.2).trans hslope_neg
  have hanti : AntitoneOn φ (Ici (3 * h)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => Real.exp (-x) - S)
      (convex_Ici (3 * h))
      (fun x _ => (hφ_der x).continuousAt.continuousWithinAt)
      (fun x _ => (hφ_der x).hasDerivWithinAt)
      (fun x hx => ((hd_anti (by simpa [interior_Ici] using hx)).trans hd_3h_neg).le)
  have hφ_μ : φ μ ≤ φ (3 * h) := hanti (by simp : 3 * h ∈ Ici (3 * h)) hge hge
  have hφ_μ0 : φ μ = 0 := by unfold φ; linarith
  linarith

/-- Barrier argument from Lemma 3 ("S near 1 is in B"):
    with `h = 1 - S ∈ (0, 1/8)` and `θ = 4 * h`, if `k * θ ≤ 1/2` and `f` solves (T)
    with `d/f → S μ < θ` at `-∞`, then `d(ξ) < θ * f(ξ)` everywhere! -/
theorem d_lt_theta_f {J' k S μ : ℝ} {f : ℝ → ℝ}
    (hJ'0 : 0 < J') (hk : 0 ≤ k) (hS0 : 0 < S) (hμ_pos : 0 < μ)
    (hh_pos : 0 < 1 - S) (hh_lt : 1 - S < 1 / 8)
    (hkθ : k * (4 * (1 - S)) ≤ 1 / 2)
    (hμ_eq : S * μ = hSeq μ 1)
    (hder : ∀ ξ, HasDerivAt f (deriv f ξ) ξ)
    (hode : ∀ ξ, S * deriv f ξ =
      (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1)))
    (hf_pos : ∀ ξ, 0 < f ξ)
    (hd_pos : ∀ ξ, 0 < f ξ - f (ξ - 1))
    (hinit : ∃ ξ₀, ∀ ξ ≤ ξ₀, f ξ - f (ξ - 1) < 4 * (1 - S) * f ξ) :
    ∀ ξ, f ξ - f (ξ - 1) < 4 * (1 - S) * f ξ := by
  set h := 1 - S
  set θ := 4 * h
  have hS_eq : S = 1 - h := by dsimp [h]; ring
  set d : ℝ → ℝ := fun ξ => f ξ - f (ξ - 1)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun ξ => (hder ξ).continuousAt
  have hd_cont : Continuous d := hf_cont.sub (hf_cont.comp (continuous_id.sub continuous_const))
  -- Key inequality: 1 - exp(-θ/S) < θ for 0 < h < 1/8
  have hbarrier_ineq : 1 - Real.exp (-θ / S) < θ := by
    have hθ_pos : 0 < θ := by dsimp [θ]; linarith
    -- Suffices to show -θ/S > log(1 - θ), or equivalently exp(-θ/S) > 1 - θ
    -- Using exp(-x) ≥ 1 - x + x^2/2 - x^3/6 at x = θ/S = 4h/(1-h):
    -- 1 - θ/S + (θ/S)^2/2 - (θ/S)^3/6 > 1 - θ  <=>  θ - θ/S + θ^2/(2S^2) - θ^3/(6S^3) > 0
    -- Multiply by 6S^3: θ * (6 S^3 - 6 S^2 + 3 S θ - θ^2) > 0
    -- With S = 1 - h, θ = 4h: 6 S^2 (S - 1) + 3 S (4h) - 16 h^2 = h * (-6(1-h)^2 + 12(1-h) - 16h)
    -- = h * (6 - 16h - 6h^2) > 0 for h < 1/8!
    have hx_nn : 0 ≤ θ / S := div_nonneg hθ_pos.le hS0.le
    have hexp_ge : 1 - (θ / S) + (θ / S) ^ 2 / 2 - (θ / S) ^ 3 / 6 ≤ Real.exp (-(θ / S)) := by
      set x := θ / S
      set ψ : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
      have hψ_der : ∀ t : ℝ, HasDerivAt ψ (-Real.exp (-t) + 1 - t + t ^ 2 / 2) t := fun t => by
        unfold ψ
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        have hp2 := (hasDerivAt_pow 2 t).div_const 2
        have hp3 := (hasDerivAt_pow 3 t).div_const 6
        have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6) (-1 + t - t ^ 2 / 2) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add hp2).sub hp3
            |>.congr_deriv (by ring)
        exact (h1.sub h2).congr_deriv (by ring)
      have hψ1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ -Real.exp (-t) + 1 - t + t ^ 2 / 2 := by
        intro t ht
        set ψ1 : ℝ → ℝ := fun s => -Real.exp (-s) + 1 - s + s ^ 2 / 2
        have hψ1_der : ∀ s : ℝ, HasDerivAt ψ1 (Real.exp (-s) - 1 + s) s := fun s => by
          unfold ψ1
          have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
            (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
          have hp2 := (hasDerivAt_pow 2 s).div_const 2
          exact (((h1.neg.add_const 1).sub (hasDerivAt_id s)).add hp2).congr_deriv (by ring)
        have hmono : MonotoneOn ψ1 (Ici 0) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => Real.exp (-s) - 1 + s)
            (convex_Ici 0)
            (fun s _ => (hψ1_der s).continuousAt.continuousWithinAt)
            (fun s _ => (hψ1_der s).hasDerivWithinAt)
            (fun s _ => by linarith [Real.add_one_le_exp (-s)])
        have h0 : ψ1 0 = 0 := by simp [ψ1]
        exact h0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
      have hmono : MonotoneOn ψ (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -Real.exp (-t) + 1 - t + t ^ 2 / 2)
          (convex_Ici 0)
          (fun t _ => (hψ_der t).continuousAt.continuousWithinAt)
          (fun t _ => (hψ_der t).hasDerivWithinAt)
          (fun t ht => hψ1_nn t (le_of_lt (by simpa [interior_Ici] using ht)))
      have h0 : ψ 0 = 0 := by simp [ψ]
      have := h0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) hx_nn hx_nn
      unfold ψ at this; linarith
    have hpoly : 1 - θ < 1 - (θ / S) + (θ / S) ^ 2 / 2 - (θ / S) ^ 3 / 6 := by
      have hS_ne : S ≠ 0 := hS0.ne'
      have hdiff : (1 - (θ / S) + (θ / S) ^ 2 / 2 - (θ / S) ^ 3 / 6) - (1 - θ) =
          θ * h * (6 - 16 * h - 6 * h ^ 2) / (6 * S ^ 3) := by
        rw [hS_eq]; dsimp [θ]; field_simp [show (1 - h : ℝ) ≠ 0 by linarith]; ring
      have hpos : 0 < θ * h * (6 - 16 * h - 6 * h ^ 2) / (6 * S ^ 3) := by
        apply div_pos
        · apply mul_pos (mul_pos hθ_pos hh_pos)
          nlinarith [sq_nonneg h]
        · positivity
      linarith
    rw [neg_div]; linarith
  -- Now prove d(ξ) < θ * f(ξ) for all ξ by contradiction at first crossing ξ₁
  obtain ⟨ξ₀, hξ₀⟩ := hinit
  by_contra hbad
  push Not at hbad
  set Z : Set ℝ := {ξ | ξ₀ ≤ ξ ∧ θ * f ξ ≤ d ξ}
  have hZ_ne : Z.Nonempty := by
    obtain ⟨ξ, hξ⟩ := hbad
    have hge : ξ₀ ≤ ξ := by
      by_contra hlt; push Not at hlt; linarith [hξ₀ ξ hlt.le]
    exact ⟨ξ, hge, hξ⟩
  have hZ_bdd : BddBelow Z := ⟨ξ₀, fun ξ hξ => hξ.1⟩
  have hZ_closed : IsClosed Z :=
    isClosed_Ici.inter (isClosed_le (continuous_const.mul hf_cont) hd_cont)
  set ξ₁ := sInf Z
  have hξ₁_mem : ξ₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hlt_before : ∀ τ < ξ₁, d τ < θ * f τ := by
    intro τ hτ
    by_cases h0 : τ ≤ ξ₀
    · exact hξ₀ τ h0
    · push Not at h0
      by_contra hge; push Not at hge
      linarith [csInf_le hZ_bdd ⟨h0.le, hge⟩]
  -- On [ξ₁ - 1, ξ₁], (log f)' = f' / f ≤ θ / S, so f(ξ₁ - 1) ≥ f(ξ₁) * exp(-θ / S)
  set g : ℝ → ℝ := fun τ => Real.log (f τ) - (θ / S) * τ
  have hg_der : ∀ τ : ℝ, HasDerivAt g (deriv f τ / f τ - θ / S) τ := fun τ => by
    unfold g
    exact ((hder τ).log (hf_pos τ).ne').sub
      (((hasDerivAt_id τ).const_mul (θ / S)).congr_deriv (by ring))
  have hg_anti : AntitoneOn g (Icc (ξ₁ - 1) ξ₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun τ => deriv f τ / f τ - θ / S)
      (convex_Icc (ξ₁ - 1) ξ₁)
      (fun τ _ => (hg_der τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hg_der τ).hasDerivWithinAt) ?_
    intro τ hτ
    have hτ_lt : τ < ξ₁ := (by simpa [interior_Icc] using hτ : τ ∈ Ioo (ξ₁ - 1) ξ₁).2
    have hd_lt : d τ < θ * f τ := hlt_before τ hτ_lt
    have hq_le1 : 1 - J' * ((1 - k) * f τ + k * f (τ - 1)) ≤ 1 := by
      have h1 : (1 - k) * f τ + k * f (τ - 1) = f τ - k * d τ := by dsimp [d]; ring
      rw [h1]
      have h2 : k * d τ ≤ (1 / 2) * f τ := by
        have := mul_le_mul_of_nonneg_left hd_lt.le hk
        nlinarith [hf_pos τ]
      nlinarith [hf_pos τ]
    have hode_τ := hode τ
    have hderiv_le : deriv f τ ≤ (θ / S) * f τ := by
      have h1 : S * deriv f τ ≤ d τ := by
        rw [hode_τ]
        exact mul_le_of_le_one_left (hd_pos τ).le hq_le1
      rw [div_mul_eq_mul_div, le_div_iff₀ hS0]
      linarith
    have := (div_le_iff₀ (hf_pos τ)).mpr hderiv_le
    linarith
  have hlog_le : g ξ₁ ≤ g (ξ₁ - 1) := hg_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hratio : Real.exp (-(θ / S)) ≤ f (ξ₁ - 1) / f ξ₁ := by
    have h1 : Real.log (f ξ₁) - Real.log (f (ξ₁ - 1)) ≤ θ / S := by
      unfold g at hlog_le; linarith
    have h2 : -(θ / S) ≤ Real.log (f (ξ₁ - 1) / f ξ₁) := by
      rw [Real.log_div (hf_pos _).ne' (hf_pos _).ne']; linarith
    calc Real.exp (-(θ / S)) ≤ Real.exp (Real.log (f (ξ₁ - 1) / f ξ₁)) := Real.exp_le_exp.mpr h2
      _ = f (ξ₁ - 1) / f ξ₁ := Real.exp_log (div_pos (hf_pos _) (hf_pos _))
  have hd_lt : d ξ₁ < θ * f ξ₁ := by
    have h1 : f ξ₁ * Real.exp (-(θ / S)) ≤ f (ξ₁ - 1) := by
      have := (le_div_iff₀ (hf_pos ξ₁)).mp hratio; linarith
    have h2 : d ξ₁ ≤ f ξ₁ * (1 - Real.exp (-(θ / S))) := by dsimp [d]; linarith
    have h3 : f ξ₁ * (1 - Real.exp (-(θ / S))) < θ * f ξ₁ := by
      have := mul_lt_mul_of_pos_left (by rwa [neg_div] at hbarrier_ineq) (hf_pos ξ₁)
      linarith
    linarith
  linarith [hξ₁_mem.2]

end FamaWavesExist

-- Axiom checks
#print axioms FamaWavesExist.hSeq_denom_ge_sq
#print axioms FamaWavesExist.BSeq_eq_catalan
#print axioms FamaWavesExist.abs_bCoeff_le_BSeq
#print axioms FamaWavesExist.abs_bCoeff_le_pow
#print axioms FamaWavesExist.wave_at_neg_infty
#print axioms FamaWavesExist.no_first_zero_d
#print axioms FamaWavesExist.no_supercritical_limit
#print axioms FamaWavesExist.trapping_estimate
#print axioms FamaWavesExist.connectedness_step
#print axioms FamaWavesExist.mu_lt_three_h
#print axioms FamaWavesExist.d_lt_theta_f
