import Mathlib

/-!
Giambartolomei, Mallmann-Trenn, Saona, "IID Prophet Inequality with Random Horizon:
Going Beyond Increasing Hazard Rates" (arXiv 2407.11752v4), conjecture of Sections 1.3 and 4.2:
no single-threshold constant-approximation is possible on the DHR class.
-/

open Finset

namespace DHRProphet

/-! ### The model: values are i.i.d. on a finite set, the horizon is `n + 1` with prob. `μ n` -/

variable {β : Type*} [Fintype β]

/-- Expectation of `g` over `h` i.i.d. draws with weights `wt`. -/
def Ex (wt : β → ℝ) (h : ℕ) (g : (Fin h → β) → ℝ) : ℝ :=
  ∑ f : Fin h → β, (∏ t, wt (f t)) * g f

/-- The gambler's reward: the value of the first accepted draw, `0` if none is accepted. -/
def reward (acc : β → Bool) (val : β → ℝ) : (h : ℕ) → (Fin h → β) → ℝ
  | 0, _ => 0
  | h + 1, f => if acc (f 0) then val (f 0) else reward acc val h (Fin.tail f)

/-- The prophet's reward: the largest of the `h` values. -/
noncomputable def best (val : β → ℝ) (h : ℕ) (f : Fin h → β) : ℝ := ⨆ t, val (f t)

/-- A draw is a value `x` together with an independent coin with `P(true) = q`. -/
def coinWt {α : Type*} (P : α → ℝ) (q : ℝ) : α × Bool → ℝ :=
  fun y => P y.1 * (if y.2 then q else 1 - q)

/-- Single threshold `π` with randomised tie-breaking by the coin. -/
noncomputable def thr {α : Type*} (val : α → ℝ) (π : ℝ) : α × Bool → Bool :=
  fun y => decide (π < val y.1 ∨ (val y.1 = π ∧ y.2 = true))

/-- Expected return of the single-threshold rule against the random horizon. -/
noncomputable def gambler {α : Type*} [Fintype α] (μ : ℕ → ℝ) (P val : α → ℝ) (π q : ℝ) : ℝ :=
  ∑' n, μ n * Ex (coinWt P q) (n + 1) (reward (thr val π) (fun y => val y.1) (n + 1))

/-- Expected maximum over the random horizon. -/
noncomputable def prophet {α : Type*} [Fintype α] (μ : ℕ → ℝ) (P val : α → ℝ) : ℝ :=
  ∑' n, μ n * Ex P (n + 1) (best val (n + 1))

/-- `P(H ≥ n + 1)`. -/
noncomputable def surv (μ : ℕ → ℝ) (n : ℕ) : ℝ := ∑' m, μ (m + n)

/-- Decreasing hazard rate: `P(H = h) / P(H ≥ h)` is nonincreasing on `h ≥ 1`. -/
def IsDHR (μ : ℕ → ℝ) : Prop := Antitone fun n => μ n / surv μ n

/-! ### General facts on finite i.i.d. expectations -/

lemma Ex_succ (wt : β → ℝ) (h : ℕ) (g : (Fin (h + 1) → β) → ℝ) :
    Ex wt (h + 1) g = ∑ a, wt a * Ex wt h (fun f => g (Fin.cons a f)) := by
  unfold Ex
  rw [← (Fin.consEquiv (fun _ : Fin (h + 1) => β)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

lemma Ex_const (wt : β → ℝ) (h : ℕ) (c : ℝ) : Ex wt h (fun _ => c) = (∑ a, wt a) ^ h * c := by
  unfold Ex
  rw [← sum_mul, ← Fintype.prod_sum (fun (_ : Fin h) a => wt a)]
  simp

lemma Ex_reward (wt : β → ℝ) (h1 : ∑ a, wt a = 1) (acc : β → Bool) (val : β → ℝ) (h : ℕ) :
    Ex wt h (reward acc val h) =
      (∑ a, if acc a then wt a * val a else 0) *
        ∑ t ∈ range h, (1 - ∑ a, if acc a then wt a else 0) ^ t := by
  set s := ∑ a, if acc a then wt a * val a else 0 with hs
  set r := ∑ a, if acc a then wt a else 0 with hr
  induction h with
  | zero => simp [Ex, reward]
  | succ h ih =>
    have key : ∀ a, wt a * Ex wt h (fun f => reward acc val (h + 1) (Fin.cons a f)) =
        (if acc a then wt a * val a else 0) +
          (wt a - if acc a then wt a else 0) * Ex wt h (reward acc val h) := by
      intro a
      by_cases ha : acc a = true
      · have : (fun f : Fin h → β => reward acc val (h + 1) (Fin.cons a f)) = fun _ => val a := by
          funext f; simp [reward, ha]
        rw [this, Ex_const, h1]; simp [ha]
      · have : (fun f : Fin h → β => reward acc val (h + 1) (Fin.cons a f)) =
            reward acc val h := by
          funext f; simp [reward, ha]
        rw [this]; simp [ha]
    rw [Ex_succ, sum_congr rfl fun a _ => key a, sum_add_distrib, ← sum_mul, sum_sub_distrib, h1,
      ← hs, ← hr, ih, sum_range_succ', pow_zero]
    simp only [pow_succ, ← sum_mul]
    ring

/-! ### The hard instance -/

noncomputable def p (k : ℕ) : ℝ := (1 / 6) ^ k

/-- `P(X ≥ v i)`. -/
noncomputable def R (K i : ℕ) : ℝ := if i ≤ K then (1 / 6) ^ i else 0

/-- The value levels. -/
noncomputable def v (i : ℕ) : ℝ := 6 ^ i / (i * (i + 1))

noncomputable def Z (K : ℕ) : ℝ := ∑ k ∈ Icc 1 K, p k

/-- Mixture weights. -/
noncomputable def w (K k : ℕ) : ℝ := p k / Z K

/-- Horizon law: a mixture of geometric laws, `μ n = P(H = n + 1)`. -/
noncomputable def mu (K n : ℕ) : ℝ := ∑ k ∈ Icc 1 K, w K k * p k * (1 - p k) ^ n

noncomputable def P (K : ℕ) (i : Fin (K + 1)) : ℝ := R K i - R K (i + 1)

noncomputable def val (K : ℕ) (i : Fin (K + 1)) : ℝ := v i

lemma p_pos (k : ℕ) : 0 < p k := by unfold p; positivity

lemma p_lt_one {k : ℕ} (hk : 1 ≤ k) : p k < 1 := by
  unfold p; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

lemma p_le_one (k : ℕ) : p k ≤ 1 := by
  unfold p; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma v_zero : v 0 = 0 := by simp [v]

lemma v_nonneg (i : ℕ) : 0 ≤ v i := by unfold v; positivity

lemma v_step (i : ℕ) (hi : 1 ≤ i) : 2 * v i ≤ v (i + 1) := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  unfold v
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  have h6 : (0 : ℝ) < 6 ^ i := by positivity
  have : 0 ≤ (6 : ℝ) ^ i * ((i + 1) * (4 * i - 4)) := by
    apply mul_nonneg h6.le
    apply mul_nonneg <;> linarith
  nlinarith

lemma v_strictMono : StrictMono v := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · norm_num [v]
  · have h1 := v_step i hi
    have h2 : 0 < v i := by
      unfold v
      have : (0 : ℝ) < i := by exact_mod_cast hi
      positivity
    linarith

lemma half_le_diff (i : ℕ) (hi : 1 ≤ i) : v i / 2 ≤ v i - v (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num [v]
  · have := v_step j hj
    linarith

lemma v_mul_R {K i : ℕ} (hi : 1 ≤ i) (hK : i ≤ K) : R K i * v i = 1 / i - 1 / (i + 1) := by
  have h1 : (0 : ℝ) < i := by exact_mod_cast hi
  have h6 : (1 / 6 : ℝ) ^ i * 6 ^ i = 1 := by rw [← mul_pow]; norm_num
  unfold R v
  rw [ite_eq_left hK, ← mul_div_assoc, h6]
  field_simp
  ring

lemma R_succ_le (K i : ℕ) : R K (i + 1) ≤ R K i := by
  unfold R
  split_ifs with h1 h2
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · omega
  · positivity
  · exact le_rfl

lemma R_nonneg (K i : ℕ) : 0 ≤ R K i := by unfold R; split_ifs <;> positivity

lemma R_le_one (K i : ℕ) : R K i ≤ 1 := by
  unfold R; split_ifs
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · exact zero_le_one

lemma R_zero (K : ℕ) : R K 0 = 1 := by simp [R]

lemma R_top (K : ℕ) : R K (K + 1) = 0 := by simp [R]

lemma P_nonneg (K : ℕ) (i) : 0 ≤ P K i := sub_nonneg.2 (R_succ_le K i)

lemma sum_P_from (K j : ℕ) (hj : j ≤ K + 1) : ∑ i ∈ Ico j (K + 1), (R K i - R K (i + 1)) = R K j := by
  have := sum_Ico_sub (fun i => -R K i) hj
  simp only [R_top, neg_zero, sub_neg_eq_add, zero_add] at this
  rw [← this]
  exact sum_congr rfl fun i _ => by ring

lemma sum_P (K : ℕ) : ∑ i, P K i = 1 := by
  unfold P
  rw [Fin.sum_univ_eq_sum_range (fun i => R K i - R K (i + 1)), range_eq_Ico,
    sum_P_from K 0 (by omega), R_zero]

lemma Z_pos {K : ℕ} (hK : 1 ≤ K) : 0 < Z K :=
  sum_pos (fun k _ => p_pos k) ⟨1, mem_Icc.2 ⟨le_rfl, hK⟩⟩

lemma w_nonneg (K k : ℕ) : 0 ≤ w K k :=
  div_nonneg (p_pos k).le (sum_nonneg fun k _ => (p_pos k).le)

lemma sum_w {K : ℕ} (hK : 1 ≤ K) : ∑ k ∈ Icc 1 K, w K k = 1 := by
  unfold w
  rw [← sum_div]
  exact div_self (Z_pos hK).ne'

/-! ### The horizon law -/

lemma q_nonneg (k : ℕ) : 0 ≤ 1 - p k := sub_nonneg.2 (p_le_one k)

lemma q_lt (k : ℕ) : 1 - p k < 1 := by linarith [p_pos k]

lemma mu_nonneg (K n : ℕ) : 0 ≤ mu K n :=
  sum_nonneg fun k _ => mul_nonneg (mul_nonneg (w_nonneg K k) (p_pos k).le)
    (pow_nonneg (q_nonneg k) n)

lemma hasSum_mu_geom (K : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun n => mu K n * x ^ n)
      (∑ k ∈ Icc 1 K, w K k * p k / (1 - (1 - p k) * x)) := by
  have : (fun n => mu K n * x ^ n) =
      fun n => ∑ k ∈ Icc 1 K, w K k * p k * ((1 - p k) * x) ^ n := by
    funext n
    unfold mu
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
  rw [this]
  refine hasSum_sum fun k _ => ?_
  rw [div_eq_mul_inv]
  refine (hasSum_geometric_of_lt_one (mul_nonneg (q_nonneg k) hx0) ?_).mul_left _
  calc (1 - p k) * x ≤ (1 - p k) * 1 := mul_le_mul_of_nonneg_left hx1 (q_nonneg k)
    _ < 1 := by simpa using q_lt k

lemma hasSum_mu {K : ℕ} (hK : 1 ≤ K) : HasSum (mu K) 1 := by
  have h := hasSum_mu_geom K 1 zero_le_one le_rfl
  simp only [one_pow, mul_one, sub_sub_cancel] at h
  have e : ∑ k ∈ Icc 1 K, w K k * p k / p k = 1 := by
    rw [← sum_w hK]
    exact sum_congr rfl fun k _ => mul_div_cancel_right₀ _ (p_pos k).ne'
  rwa [e] at h

lemma summable_mean (K : ℕ) : Summable fun n : ℕ => ((n : ℝ) + 1) * mu K n := by
  have : (fun n : ℕ => ((n : ℝ) + 1) * mu K n) =
      fun n : ℕ => ∑ k ∈ Icc 1 K, w K k * p k * (((n : ℝ) + 1) * (1 - p k) ^ n) := by
    funext n
    unfold mu
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [this]
  refine summable_sum fun k _ => Summable.mul_left _ ?_
  have hn : ‖1 - p k‖ < 1 := by
    rw [Real.norm_of_nonneg (q_nonneg k)]; exact q_lt k
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h2 := summable_geometric_of_norm_lt_one hn
  refine (h1.add h2).congr fun n => ?_
  ring

lemma surv_eq (K n : ℕ) : surv (mu K) n = ∑ k ∈ Icc 1 K, w K k * (1 - p k) ^ n := by
  refine HasSum.tsum_eq ?_
  have : (fun m => mu K (m + n)) =
      fun m => ∑ k ∈ Icc 1 K, (w K k * p k * (1 - p k) ^ n) * (1 - p k) ^ m := by
    funext m
    unfold mu
    exact sum_congr rfl fun k _ => by rw [pow_add]; ring
  rw [this]
  refine hasSum_sum fun k _ => ?_
  have h := (hasSum_geometric_of_lt_one (q_nonneg k) (q_lt k)).mul_left
    (w K k * p k * (1 - p k) ^ n)
  rw [sub_sub_cancel] at h
  have e : w K k * p k * (1 - p k) ^ n * (p k)⁻¹ = w K k * (1 - p k) ^ n := by
    have := (p_pos k).ne'
    field_simp
  rwa [e] at h

lemma surv_pos {K : ℕ} (hK : 1 ≤ K) (n : ℕ) : 0 < surv (mu K) n := by
  rw [surv_eq]
  refine sum_pos' (fun k _ => mul_nonneg (w_nonneg K k) (pow_nonneg (q_nonneg k) n)) ?_
  refine ⟨1, mem_Icc.2 ⟨le_rfl, hK⟩, mul_pos (div_pos (p_pos 1) (Z_pos hK)) (pow_pos ?_ n)⟩
  have := p_lt_one (le_refl 1)
  linarith

lemma surv_succ (K n : ℕ) : surv (mu K) (n + 1) = surv (mu K) n - mu K n := by
  rw [surv_eq, surv_eq, mu, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [pow_succ]; ring

lemma isDHR_mu {K : ℕ} (hK : 1 ≤ K) : IsDHR (mu K) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have logconv : surv (mu K) (n + 1) ^ 2 ≤ surv (mu K) n * surv (mu K) (n + 2) := by
    simp only [surv_eq]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => ?_) (fun k _ => ?_) fun k _ => ?_
    · exact mul_nonneg (w_nonneg K k) (pow_nonneg (q_nonneg k) _)
    · exact mul_nonneg (w_nonneg K k) (pow_nonneg (q_nonneg k) _)
    · exact le_of_eq (by ring)
  have a := surv_pos hK n
  have b := surv_pos hK (n + 1)
  have e1 : mu K n = surv (mu K) n - surv (mu K) (n + 1) := by rw [surv_succ]; ring
  have e2 : mu K (n + 1) = surv (mu K) (n + 1) - surv (mu K) (n + 2) := by
    rw [show n + 2 = n + 1 + 1 from rfl, surv_succ K (n + 1)]; ring
  rw [div_le_div_iff₀ b a, e1, e2]
  nlinarith

/-! ### The gambler -/

noncomputable def acc (π q : ℝ) (i : ℕ) : ℝ := if π < v i then 1 else if v i = π then q else 0

noncomputable def D (k : ℕ) (r : ℝ) : ℝ := r + p k * (1 - r)

lemma D_pos (k : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 < D k r := by
  unfold D
  rcases eq_or_lt_of_le h0 with rfl | h
  · simpa using p_pos k
  · have := mul_nonneg (p_pos k).le (sub_nonneg.2 h1)
    linarith

lemma D_mono (k : ℕ) {r r' : ℝ} (h : r ≤ r') : D k r ≤ D k r' := by
  unfold D
  nlinarith [mul_nonneg (q_nonneg k) (sub_nonneg.2 h)]

lemma sum_coin {α : Type*} [Fintype α] (P V : α → ℝ) (q π : ℝ) (g : α → ℝ) :
    (∑ a : α × Bool, if thr V π a then coinWt P q a * g a.1 else 0) =
      ∑ x, P x * (if π < V x then 1 else if V x = π then q else 0) * g x := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  by_cases h1 : π < V x
  · simp [thr, coinWt, h1]; ring
  · by_cases h2 : V x = π
    · simp [thr, coinWt, h2]
    · simp [thr, coinWt, h1, h2]

lemma gambler_eq (K : ℕ) (π q : ℝ) (r s : ℝ)
    (hr : r = ∑ i ∈ range (K + 1), (R K i - R K (i + 1)) * acc π q i)
    (hs : s = ∑ i ∈ range (K + 1), (R K i - R K (i + 1)) * acc π q i * v i)
    (r0 : 0 ≤ r) (r1 : r ≤ 1) (hrs : r = 0 → s = 0) :
    gambler (mu K) (P K) (val K) π q = ∑ k ∈ Icc 1 K, w K k * (s / D k r) := by
  have hw : ∑ a, coinWt (P K) q a = 1 := by
    rw [Fintype.sum_prod_type, ← sum_P K]
    exact sum_congr rfl fun x _ => by simp [coinWt]; ring
  have e1 : (∑ a, if thr (val K) π a then coinWt (P K) q a * val K a.1 else 0) = s := by
    rw [sum_coin (P K) (val K) q π (val K), hs,
      ← Fin.sum_univ_eq_sum_range (fun i => (R K i - R K (i + 1)) * acc π q i * v i)]
    rfl
  have e2 : (∑ a, if thr (val K) π a then coinWt (P K) q a else 0) = r := by
    have := sum_coin (P K) (val K) q π (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [this, hr, ← Fin.sum_univ_eq_sum_range (fun i => (R K i - R K (i + 1)) * acc π q i)]
    rfl
  unfold gambler
  simp only [Ex_reward _ hw, e1, e2]
  refine HasSum.tsum_eq ?_
  by_cases h : r = 0
  · simp [hrs h, hasSum_zero]
  have hx : (1 - r) ≠ 1 := by
    intro hc; apply h; linarith
  have key : ∀ n, mu K n * (s * ∑ t ∈ range (n + 1), (1 - r) ^ t) =
      s / r * (mu K n - (1 - r) * (mu K n * (1 - r) ^ n)) := by
    intro n
    rw [geom_sum_eq hx, pow_succ]
    have : (1 - r - 1) = -r := by ring
    rw [this]
    field_simp
    ring
  simp only [key]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [mu, hasSum_zero]
  have h1 := (hasSum_mu hK).sub
    ((hasSum_mu_geom K (1 - r) (by linarith) (by linarith)).mul_left (1 - r))
  have h2 := h1.mul_left (s / r)
  have e : s / r * (1 - (1 - r) * ∑ k ∈ Icc 1 K, w K k * p k / (1 - (1 - p k) * (1 - r))) =
      ∑ k ∈ Icc 1 K, w K k * (s / D k r) := by
    have one : (1 : ℝ) - (1 - r) * ∑ k ∈ Icc 1 K, w K k * p k / (1 - (1 - p k) * (1 - r)) =
        (∑ k ∈ Icc 1 K, w K k) -
          (1 - r) * ∑ k ∈ Icc 1 K, w K k * p k / (1 - (1 - p k) * (1 - r)) := by rw [sum_w hK]
    rw [one, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have d : D k r ≠ 0 := (D_pos k r0 r1).ne'
    have d' : 1 - (1 - p k) * (1 - r) = D k r := by unfold D; ring
    rw [d']
    have : w K k - (1 - r) * (w K k * p k / D k r) = w K k * (r / D k r) := by
      field_simp
      unfold D
      ring
    rw [this]
    field_simp
  rwa [e] at h2

/-- `∑ₖ wₖ / Dₖ(6⁻ᵐ) ≤ (m + 1) / Z`. -/
lemma sum_w_div_D (K m : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, w K k / D k ((1 / 6) ^ m) ≤ (m + 1) / Z K := by
  have hZ := Z_pos hK
  have h6 : (0 : ℝ) ≤ (1 / 6) ^ m := by positivity
  have h61 : (1 / 6 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have term : ∀ k ∈ Icc 1 K, w K k / D k ((1 / 6) ^ m) ≤
      (if k ≤ m then (1 : ℝ) else (1 / 6) ^ (k - m)) / Z K := by
    intro k _
    have hD := D_pos k h6 h61
    unfold w
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ hZ.le
    rw [div_le_iff₀ hD]
    split_ifs with h
    · have : p k ≤ D k ((1 / 6) ^ m) := by
        unfold D
        nlinarith [mul_nonneg h6 (q_nonneg k)]
      linarith
    · have e : p k = (1 / 6) ^ (k - m) * (1 / 6) ^ m := by
        unfold p; rw [← pow_add]; congr 1; omega
      have : (1 / 6 : ℝ) ^ m ≤ D k ((1 / 6) ^ m) := by
        unfold D
        nlinarith [mul_nonneg (p_pos k).le (sub_nonneg.2 h61)]
      conv_lhs => rw [e]
      exact mul_le_mul_of_nonneg_left this (by positivity)
  refine (sum_le_sum term).trans ?_
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ hZ.le
  have bound : ∀ n, ∑ k ∈ Icc 1 n, (if k ≤ m then (1 : ℝ) else (1 / 6) ^ (k - m)) ≤
      if n ≤ m then (n : ℝ) else m + (1 - (1 / 6) ^ (n - m)) / 5 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega)]
      by_cases h1 : n + 1 ≤ m
      · have h2 : n ≤ m := by omega
        rw [ite_eq_left h2] at ih
        rw [ite_eq_left h1, ite_eq_left h1]
        push_cast
        linarith
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : n ≤ m
        · have h3 : n = m := by omega
          rw [ite_eq_left h2] at ih
          subst h3
          rw [Nat.add_sub_cancel_left]
          norm_num
          linarith
        · rw [ite_eq_right h2] at ih
          have h3 : n + 1 - m = (n - m) + 1 := by omega
          rw [h3, pow_succ]
          have : (0 : ℝ) ≤ (1 / 6) ^ (n - m) := by positivity
          linarith
  refine (bound K).trans ?_
  split_ifs with h
  · have : (K : ℝ) ≤ m := by exact_mod_cast h
    linarith
  · have : (0 : ℝ) ≤ (1 / 6) ^ (K - m) := by positivity
    linarith

lemma gambler_le (K : ℕ) (hK : 1 ≤ K) (π q : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    gambler (mu K) (P K) (val K) π q ≤ 3 / Z K := by
  have hZ := Z_pos hK
  have acc0 : ∀ i, 0 ≤ acc π q i := fun i => by unfold acc; split_ifs <;> linarith
  have acc1 : ∀ i, acc π q i ≤ 1 := fun i => by unfold acc; split_ifs <;> linarith
  have dR : ∀ i, 0 ≤ R K i - R K (i + 1) := fun i => sub_nonneg.2 (R_succ_le K i)
  set r := ∑ i ∈ range (K + 1), (R K i - R K (i + 1)) * acc π q i with hr
  set s := ∑ i ∈ range (K + 1), (R K i - R K (i + 1)) * acc π q i * v i with hs
  have r0 : 0 ≤ r := sum_nonneg fun i _ => mul_nonneg (dR i) (acc0 i)
  have r1 : r ≤ 1 := by
    have : r ≤ ∑ i ∈ range (K + 1), (R K i - R K (i + 1)) :=
      sum_le_sum fun i _ => mul_le_of_le_one_right (dR i) (acc1 i)
    rwa [range_eq_Ico, sum_P_from K 0 (by omega), R_zero] at this
  have hrs : r = 0 → s = 0 := by
    intro h
    have hz := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (dR i) (acc0 i)).1 h
    exact sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
  rw [gambler_eq K π q r s hr hs r0 r1 hrs]
  by_cases hex : ∃ i, i < K + 1 ∧ 0 < acc π q i
  swap
  · have : s = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have : acc π q i = 0 :=
        le_antisymm (not_lt.1 fun h => hex ⟨i, mem_range.1 hi, h⟩) (acc0 i)
      simp [this]
    simp only [this, zero_div, mul_zero, sum_const_zero]
    positivity
  classical
  set j := Nat.find hex with hj
  obtain ⟨jK, jpos⟩ := Nat.find_spec hex
  rw [← hj] at jK jpos
  have below : ∀ i, i < j → acc π q i = 0 := by
    intro i hi
    have := Nat.find_min hex hi
    exact le_antisymm (not_lt.1 fun h => this ⟨by omega, h⟩) (acc0 i)
  have above : ∀ i, j < i → acc π q i = 1 := by
    intro i hi
    have hv := v_strictMono hi
    have : π ≤ v j := by
      by_contra h
      rw [not_le] at h
      unfold acc at jpos
      rw [ite_eq_right (by linarith), ite_eq_right (ne_of_lt h)] at jpos
      exact lt_irrefl _ jpos
    unfold acc
    rw [ite_eq_left (by linarith)]
  have split : ∀ f : ℕ → ℝ, ∑ i ∈ range (K + 1), (R K i - R K (i + 1)) * acc π q i * f i =
      (R K j - R K (j + 1)) * acc π q j * f j +
        ∑ i ∈ Ico (j + 1) (K + 1), (R K i - R K (i + 1)) * f i := by
    intro f
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le j) jK.le,
      sum_eq_sum_Ico_succ_bot jK]
    have h0 : ∑ i ∈ Ico 0 j, (R K i - R K (i + 1)) * acc π q i * f i = 0 :=
      sum_eq_zero fun i hi => by rw [below i (mem_Ico.1 hi).2]; ring
    rw [h0, zero_add]
    congr 1
    exact sum_congr rfl fun i hi => by
      rw [above i (by have := (mem_Ico.1 hi).1; omega), mul_one]
  set a := (R K j - R K (j + 1)) * acc π q j with ha
  set T := ∑ i ∈ Ico (j + 1) (K + 1), (R K i - R K (i + 1)) * v i with hT
  have hsT : s = a * v j + T := split v
  have hrT : r = a + R K (j + 1) := by
    have := split (fun _ => 1)
    simp only [mul_one] at this
    rw [hr, this, sum_P_from K (j + 1) (by omega)]
  have a0 : 0 ≤ a := mul_nonneg (dR j) jpos.le
  have aR : a ≤ R K j := by
    have h1 : a ≤ R K j - R K (j + 1) := mul_le_of_le_one_right (dR j) (acc1 j)
    linarith [R_nonneg K (j + 1)]
  -- the levels strictly above `j`
  have first : ∑ k ∈ Icc 1 K, w K k * (T / D k r) ≤ 2 / Z K := by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 jK) with hjK | hjK
    · have : T = 0 := by rw [hT, hjK, Ico_self, sum_empty]
      simp only [this, zero_div, mul_zero, sum_const_zero]
      positivity
    have T0 : 0 ≤ T := sum_nonneg fun i _ => mul_nonneg (dR i) (v_nonneg i)
    have Tle : T ≤ 1 / ((j : ℝ) + 1) := by
      have h1 : T ≤ ∑ i ∈ Ico (j + 1) (K + 1), (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_Ico] at hi
        push_cast
        rw [← v_mul_R (K := K) (by omega) (by omega)]
        exact mul_le_mul_of_nonneg_right (by linarith [R_nonneg K (i + 1)]) (v_nonneg i)
      have h2 := sum_Ico_sub (fun i : ℕ => -(1 / (i : ℝ))) (show j + 1 ≤ K + 1 by omega)
      simp only [sub_neg_eq_add, neg_add_eq_sub] at h2
      rw [h2] at h1
      have : (0 : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) := by positivity
      push_cast at h1 this
      linarith
    have hR : R K (j + 1) = (1 / 6) ^ (j + 1) := by unfold R; rw [ite_eq_left (by omega)]
    have h1 : ∑ k ∈ Icc 1 K, w K k * (T / D k r) ≤
        T * ∑ k ∈ Icc 1 K, w K k / D k ((1 / 6) ^ (j + 1)) := by
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      have hD : D k ((1 / 6) ^ (j + 1)) ≤ D k r := D_mono k (by rw [← hR]; linarith)
      have hDp : 0 < D k ((1 / 6) ^ (j + 1)) :=
        D_pos k (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      calc w K k * (T / D k r) ≤ w K k * (T / D k ((1 / 6) ^ (j + 1))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left T0 hDp hD) (w_nonneg K k)
        _ = T * (w K k / D k ((1 / 6) ^ (j + 1))) := by ring
    refine h1.trans ?_
    refine (mul_le_mul Tle (sum_w_div_D K (j + 1) hK)
      (sum_nonneg fun k _ => div_nonneg (w_nonneg K k)
        (D_pos k (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).le)
      (by positivity)).trans ?_
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hZ]
    push_cast
    nlinarith [mul_nonneg hj0 hZ.le]
  -- the level `j` itself
  have second : ∑ k ∈ Icc 1 K, w K k * (a * v j / D k r) ≤ 1 / Z K := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · simp only [h0, v_zero, mul_zero, zero_div, sum_const_zero]
      positivity
    have hjK : j ≤ K := by omega
    have hR : R K j = (1 / 6) ^ j := by unfold R; rw [ite_eq_left hjK]
    have h1 : ∑ k ∈ Icc 1 K, w K k * (a * v j / D k r) ≤
        (R K j * v j) * ∑ k ∈ Icc 1 K, w K k / D k (R K j) := by
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      have har : a ≤ r := by rw [hrT]; linarith [R_nonneg K (j + 1)]
      have Da := D_pos k a0 (aR.trans (R_le_one K j))
      have DR := D_pos k (R_nonneg K j) (R_le_one K j)
      have mono : a / D k r ≤ R K j / D k (R K j) := by
        refine (div_le_div_of_nonneg_left a0 Da (D_mono k har)).trans ?_
        rw [div_le_div_iff₀ Da DR]
        unfold D
        nlinarith [mul_le_mul_of_nonneg_left aR (p_pos k).le]
      calc w K k * (a * v j / D k r) = (w K k * v j) * (a / D k r) := by ring
        _ ≤ (w K k * v j) * (R K j / D k (R K j)) :=
            mul_le_mul_of_nonneg_left mono (mul_nonneg (w_nonneg K k) (v_nonneg j))
        _ = R K j * v j * (w K k / D k (R K j)) := by ring
    refine h1.trans ?_
    have h2 := sum_w_div_D K j hK
    rw [← hR] at h2
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (R_nonneg K j) (v_nonneg j))).trans ?_
    rw [v_mul_R h0 hjK]
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h0
    have e : (1 / (j : ℝ) - 1 / (j + 1)) * ((j + 1) / Z K) = (1 / j) / Z K := by
      have : (j : ℝ) ≠ 0 := by positivity
      have := hZ.ne'
      field_simp
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hZ.le
    rw [div_le_one (by positivity)]
    exact hj1
  have : ∑ k ∈ Icc 1 K, w K k * (s / D k r) =
      ∑ k ∈ Icc 1 K, w K k * (a * v j / D k r) + ∑ k ∈ Icc 1 K, w K k * (T / D k r) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [hsT]; ring
  rw [this, show (3 : ℝ) / Z K = 1 / Z K + 2 / Z K by ring]
  exact add_le_add second first

/-! ### The prophet -/


/-- Layer-cake: the maximum is the sum of the increments of the levels reached. -/
lemma best_eq (K h : ℕ) (hh : 0 < h) (f : Fin h → Fin (K + 1)) :
    best (val K) h f =
      ∑ i ∈ Icc 1 K, (v i - v (i - 1)) * (1 - if ∀ t, (f t : ℕ) < i then 1 else 0) := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  obtain ⟨t0, -, ht0⟩ := exists_max_image univ (fun t => (f t : ℕ)) univ_nonempty
  set m := (f t0 : ℕ) with hm
  have hbest : best (val K) h f = v m := by
    unfold best val
    exact le_antisymm (ciSup_le fun t => v_strictMono.monotone (ht0 t (mem_univ _)))
      (le_ciSup (f := fun t => v (f t)) (Finite.bddAbove_range _) t0)
  have hiff : ∀ i, (∀ t, (f t : ℕ) < i) ↔ m < i := fun i =>
    ⟨fun H => H t0, fun H t => lt_of_le_of_lt (ht0 t (mem_univ _)) H⟩
  have mK : m ≤ K := Nat.lt_succ_iff.1 (f t0).isLt
  have tel : ∀ n, ∑ i ∈ Icc 1 n, (v i - v (i - 1)) = v n := by
    intro n
    induction n with
    | zero => simp [v_zero]
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      ring
  rw [hbest, ← tel m]
  have : ∀ i ∈ Icc 1 K, (v i - v (i - 1)) * (1 - if ∀ t, (f t : ℕ) < i then 1 else 0) =
      if i ≤ m then v i - v (i - 1) else 0 := by
    intro i _
    simp only [hiff]
    split_ifs with h1 h2 h2
    · omega
    · ring
    · ring
    · omega
  rw [sum_congr rfl this, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_Icc]
  omega

lemma sum_P_lt (K i : ℕ) (hi : i ≤ K) :
    ∑ x : Fin (K + 1), (if (x : ℕ) < i then P K x else 0) = 1 - R K i := by
  unfold P
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < i then R K x - R K (x + 1) else 0),
    ← sum_filter]
  have e : (range (K + 1)).filter (fun x => x < i) = Ico 0 i := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  have h := sum_Ico_consecutive (fun x => R K x - R K (x + 1)) (Nat.zero_le i)
    (show i ≤ K + 1 by omega)
  rw [sum_P_from K i (by omega), sum_P_from K 0 (by omega), R_zero] at h
  rw [e]
  linarith

lemma Ex_best (K h : ℕ) (hh : 0 < h) :
    Ex (P K) h (best (val K) h) = ∑ i ∈ Icc 1 K, (v i - v (i - 1)) * (1 - (1 - R K i) ^ h) := by
  unfold Ex
  simp only [best_eq K h hh, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have tot : ∑ f : Fin h → Fin (K + 1), ∏ t, P K (f t) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin h) a => P K a)]
    simp [sum_P]
  have low : ∑ f : Fin h → Fin (K + 1), (∏ t, P K (f t)) * (if ∀ t, (f t : ℕ) < i then 1 else 0) =
      (1 - R K i) ^ h := by
    have : ∀ f : Fin h → Fin (K + 1),
        (∏ t, P K (f t)) * (if ∀ t, (f t : ℕ) < i then 1 else 0) =
          ∏ t, (if (f t : ℕ) < i then P K (f t) else 0) := by
      intro f
      split_ifs with H
      · rw [mul_one]
        exact prod_congr rfl fun t _ => (ite_eq_left (H t)).symm
      · rw [mul_zero]
        obtain ⟨t, ht⟩ := not_forall.1 H
        exact (prod_eq_zero (mem_univ t) (ite_eq_right ht)).symm
    rw [sum_congr rfl fun f _ => this f,
      ← Fintype.prod_sum (fun (_ : Fin h) (a : Fin (K + 1)) => if (a : ℕ) < i then P K a else 0),
      sum_P_lt K i (mem_Icc.1 hi).2]
    simp
  have : ∀ f : Fin h → Fin (K + 1),
      (∏ t, P K (f t)) * ((v i - v (i - 1)) * (1 - if ∀ t, (f t : ℕ) < i then 1 else 0)) =
      (v i - v (i - 1)) *
        (∏ t, P K (f t) - (∏ t, P K (f t)) * (if ∀ t, (f t : ℕ) < i then 1 else 0)) :=
    fun f => by ring
  rw [sum_congr rfl fun f _ => this f, ← mul_sum, sum_sub_distrib, tot, low]

lemma prophet_eq (K : ℕ) (hK : 1 ≤ K) :
    prophet (mu K) (P K) (val K) =
      ∑ i ∈ Icc 1 K, (v i - v (i - 1)) * ∑ k ∈ Icc 1 K, w K k * (R K i / D k (R K i)) := by
  unfold prophet
  refine HasSum.tsum_eq ?_
  have : (fun n => mu K n * Ex (P K) (n + 1) (best (val K) (n + 1))) =
      fun n => ∑ i ∈ Icc 1 K, (v i - v (i - 1)) *
        (mu K n - (1 - R K i) * (mu K n * (1 - R K i) ^ n)) := by
    funext n
    rw [Ex_best K (n + 1) (by omega), mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
  rw [this]
  refine hasSum_sum fun i _ => HasSum.mul_left _ ?_
  have r0 := R_nonneg K i
  have r1 := R_le_one K i
  have h1 := (hasSum_mu hK).sub
    ((hasSum_mu_geom K (1 - R K i) (by linarith) (by linarith)).mul_left (1 - R K i))
  have e : 1 - (1 - R K i) * ∑ k ∈ Icc 1 K, w K k * p k / (1 - (1 - p k) * (1 - R K i)) =
      ∑ k ∈ Icc 1 K, w K k * (R K i / D k (R K i)) := by
    have one : (1 : ℝ) - (1 - R K i) *
        ∑ k ∈ Icc 1 K, w K k * p k / (1 - (1 - p k) * (1 - R K i)) =
        (∑ k ∈ Icc 1 K, w K k) - (1 - R K i) *
          ∑ k ∈ Icc 1 K, w K k * p k / (1 - (1 - p k) * (1 - R K i)) := by rw [sum_w hK]
    rw [one, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have d : D k (R K i) ≠ 0 := (D_pos k r0 r1).ne'
    have d' : 1 - (1 - p k) * (1 - R K i) = D k (R K i) := by unfold D; ring
    rw [d']
    field_simp
    unfold D
    ring
  rwa [e] at h1

lemma le_prophet (K : ℕ) (hK : 1 ≤ K) :
    ((∑ k ∈ range K, 1 / ((k : ℝ) + 1)) - 1) / (4 * Z K) ≤ prophet (mu K) (P K) (val K) := by
  have hZ := Z_pos hK
  rw [prophet_eq K hK]
  simp only [mul_sum]
  rw [sum_comm]
  -- keep only the levels `i ≥ k`
  have step : ∀ k ∈ Icc 1 K, (1 / (k : ℝ) - 1 / (K + 1)) / (4 * Z K) ≤
      ∑ i ∈ Icc 1 K, (v i - v (i - 1)) * (w K k * (R K i / D k (R K i))) := by
    intro k hk
    rw [mem_Icc] at hk
    have nonneg : ∀ i ∈ Icc 1 K, 0 ≤ (v i - v (i - 1)) * (w K k * (R K i / D k (R K i))) := by
      intro i _
      refine mul_nonneg (sub_nonneg.2 (v_strictMono.monotone (Nat.sub_le i 1)))
        (mul_nonneg (w_nonneg K k) (div_nonneg (R_nonneg K i) ?_))
      exact (D_pos k (R_nonneg K i) (R_le_one K i)).le
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show Ico k (K + 1) ⊆ Icc 1 K by
        intro i hi; rw [mem_Ico] at hi; rw [mem_Icc]; omega) fun i hi _ => nonneg i hi)
    have tel : ∑ i ∈ Ico k (K + 1), (1 / (i : ℝ) - 1 / (i + 1)) / (4 * Z K) =
        (1 / (k : ℝ) - 1 / (K + 1)) / (4 * Z K) := by
      rw [← sum_div]
      congr 1
      have h2 := sum_Ico_sub (fun i : ℕ => -(1 / (i : ℝ))) (show k ≤ K + 1 by omega)
      simp only [sub_neg_eq_add, neg_add_eq_sub] at h2
      push_cast at h2
      exact h2
    rw [← tel]
    refine sum_le_sum fun i hi => ?_
    rw [mem_Ico] at hi
    have i1 : 1 ≤ i := by omega
    have iK : i ≤ K := by omega
    rw [← v_mul_R i1 iK]
    have hR : R K i = p i := by unfold R p; rw [ite_eq_left iK]
    have hRp : R K i ≤ p k := by
      rw [hR]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hi.1
    have DR := D_pos k (R_nonneg K i) (R_le_one K i)
    have Dle : D k (R K i) ≤ 2 * p k := by
      unfold D
      nlinarith [mul_nonneg (p_pos k).le (R_nonneg K i)]
    have h1 : R K i / (2 * p k) ≤ R K i / D k (R K i) :=
      div_le_div_of_nonneg_left (R_nonneg K i) DR Dle
    have h2 := half_le_diff i i1
    have e : R K i * v i / (4 * Z K) = (v i / 2) * (w K k * (R K i / (2 * p k))) := by
      have := (p_pos k).ne'
      have := hZ.ne'
      unfold w
      field_simp
      ring
    rw [e]
    exact mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (w_nonneg K k))
      (mul_nonneg (w_nonneg K k) (div_nonneg (R_nonneg K i) (mul_nonneg zero_le_two (p_pos k).le)))
      (sub_nonneg.2 (v_strictMono.monotone (Nat.sub_le i 1)))
  refine le_trans ?_ (sum_le_sum step)
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h : ∑ k ∈ Icc 1 K, (1 / (k : ℝ)) = ∑ k ∈ range K, 1 / ((k : ℝ) + 1) := by
    clear step hZ hK
    induction K with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]; push_cast; ring
  rw [sum_sub_distrib, h, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have : (K : ℝ) * (1 / (K + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  linarith

/-! ### Main theorem -/

/-- **No single-threshold constant-approximation exists on the DHR class.** For every `c > 0`
there are a horizon `H` with decreasing hazard rate and finite mean and a finitely supported
nonnegative value distribution such that every single-threshold rule, with any tie-breaking
probability, earns less than `c` times the prophet. -/
theorem no_constant_single_threshold_on_DHR (c : ℝ) (hc : 0 < c) :
    ∃ (m : ℕ) (μ : ℕ → ℝ) (P val : Fin m → ℝ),
      (∀ n, 0 ≤ μ n) ∧ HasSum μ 1 ∧ (Summable fun n : ℕ => ((n : ℝ) + 1) * μ n) ∧
      (∀ n, 0 < surv μ n) ∧ IsDHR μ ∧
      (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ x, 0 ≤ val x) ∧
      0 < prophet μ P val ∧
      ∀ π q : ℝ, 0 ≤ q → q ≤ 1 → gambler μ P val π q < c * prophet μ P val := by
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ 12 / c + 1 < ∑ k ∈ range K, 1 / ((k : ℝ) + 1) := by
    have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨K, h1, h2⟩ := ((h.eventually_gt_atTop (12 / c + 1)).and
      (Filter.eventually_ge_atTop 1)).exists
    exact ⟨K, h2, h1⟩
  have hZ := Z_pos hK1
  set S := ∑ k ∈ range K, 1 / ((k : ℝ) + 1)
  have hS : 0 < S - 1 := by
    have : 0 < 12 / c := by positivity
    linarith
  have hpro := le_prophet K hK1
  have pos : 0 < prophet (mu K) (P K) (val K) :=
    lt_of_lt_of_le (div_pos hS (by positivity)) hpro
  refine ⟨K + 1, mu K, P K, val K, mu_nonneg K, hasSum_mu hK1, summable_mean K, surv_pos hK1,
    isDHR_mu hK1, P_nonneg K, sum_P K, fun x => v_nonneg _, pos, fun π q q0 q1 => ?_⟩
  refine lt_of_le_of_lt (gambler_le K hK1 π q q0 q1) (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left hpro hc.le))
  have h12 : 12 < c * (S - 1) := by
    have : 12 / c < S - 1 := by linarith
    rw [div_lt_iff₀ hc] at this
    linarith
  rw [← mul_div_assoc, div_lt_div_iff₀ hZ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right h12 hZ]

/-! ### Non-vacuity: a concrete instance on which a threshold earns a positive amount -/

example : IsDHR (mu 2) ∧ HasSum (mu 2) 1 ∧ 0 < prophet (mu 2) (P 2) (val 2) ∧
    0 < gambler (mu 2) (P 2) (val 2) 0 1 := by
  refine ⟨isDHR_mu (by norm_num), hasSum_mu (by norm_num), ?_, ?_⟩
  · refine lt_of_lt_of_le (div_pos ?_ (mul_pos (by norm_num) (Z_pos (by norm_num))))
      (le_prophet 2 (by norm_num))
    norm_num [sum_range_succ]
  · have h : ∀ i : ℕ, acc 0 1 i = 1 := by
      intro i
      unfold acc
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd (le_antisymm (not_lt.1 h1) (v_nonneg i)) h2
    rw [gambler_eq 2 0 1 1 (∑ i ∈ range 3, (R 2 i - R 2 (i + 1)) * v i)]
    · refine sum_pos (fun k _ => mul_pos (div_pos (p_pos k) (Z_pos (by norm_num)))
        (div_pos ?_ (D_pos k zero_le_one le_rfl))) ⟨1, by simp⟩
      norm_num [sum_range_succ, R, v]
    · simp only [h, mul_one, sum_range_succ, sum_range_zero]
      norm_num [R]
    · simp only [h, mul_one]
    · norm_num
    · norm_num
    · norm_num

#print axioms no_constant_single_threshold_on_DHR

end DHRProphet
