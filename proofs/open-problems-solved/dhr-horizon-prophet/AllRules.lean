import Mathlib

/-!
Giambartolomei, Mallmann-Trenn, Saona, "IID Prophet Inequality with Random Horizon"
(arXiv 2407.11752v4). On the DHR class no stopping rule at all, adaptive and randomised ones
included, is a constant-factor approximation of the prophet.
-/

open Finset

namespace DHRAll

/-! ### The model -/

variable {β : Type*} [Fintype β]

/-- Expectation of `g` over `h` i.i.d. draws with weights `wt`. -/
def Ex (wt : β → ℝ) (h : ℕ) (g : (Fin h → β) → ℝ) : ℝ :=
  ∑ f : Fin h → β, (∏ t, wt (f t)) * g f

/-- A stopping rule: `φ l` is the probability of accepting the last draw of the history `l`
(all draws seen so far, oldest first), given that nothing was accepted before. It sees neither
the future nor the horizon. -/
def IsRule (φ : List β → ℝ) : Prop := ∀ l, 0 ≤ φ l ∧ φ l ≤ 1

/-- Expected (over the rule's own randomness) reward on a sequence of `h` draws. -/
def reward (val : β → ℝ) : (h : ℕ) → (List β → ℝ) → (Fin h → β) → ℝ
  | 0, _, _ => 0
  | h + 1, φ, f =>
      φ [f 0] * val (f 0) +
        (1 - φ [f 0]) * reward val h (fun l => φ (f 0 :: l)) (Fin.tail f)

/-- The prophet's reward: the largest of the `h` values. -/
noncomputable def best (val : β → ℝ) (h : ℕ) (f : Fin h → β) : ℝ := ⨆ t, val (f t)

/-- Expected return of the rule `φ` against the random horizon `H`, `P(H = n+1) = μ n`. -/
noncomputable def gambler (μ : ℕ → ℝ) (P val : β → ℝ) (φ : List β → ℝ) : ℝ :=
  ∑' n, μ n * Ex P (n + 1) (reward val (n + 1) φ)

/-- Expected maximum over the random horizon. -/
noncomputable def prophet (μ : ℕ → ℝ) (P val : β → ℝ) : ℝ :=
  ∑' n, μ n * Ex P (n + 1) (best val (n + 1))

/-- `P(H ≥ n + 1)`. -/
noncomputable def surv (μ : ℕ → ℝ) (n : ℕ) : ℝ := ∑' m, μ (m + n)

/-- Decreasing hazard rate: `P(H = h) / P(H ≥ h)` is nonincreasing on `h ≥ 1`. -/
def IsDHR (μ : ℕ → ℝ) : Prop := Antitone fun n => μ n / surv μ n

/-! ### A deterministic rule is what one expects -/

omit [Fintype β] in
/-- For the rule "stop as soon as the history lies in `A`", the reward is the value of the first
draw whose history lies in `A`, and `0` if there is none. -/
lemma reward_det (val : β → ℝ) (A : List β → Prop) [DecidablePred A] (h : ℕ) (f : Fin h → β) :
    (∀ i : Fin h, A ((List.ofFn f).take (i + 1)) →
        (∀ j : Fin h, j < i → ¬ A ((List.ofFn f).take (j + 1))) →
        reward val h (fun l => if A l then 1 else 0) f = val (f i)) ∧
    ((∀ i : Fin h, ¬ A ((List.ofFn f).take (i + 1))) →
        reward val h (fun l => if A l then 1 else 0) f = 0) := by
  induction h generalizing A with
  | zero => exact ⟨fun i => i.elim0, fun _ => rfl⟩
  | succ h ih =>
    have key := ih (fun l => A (f 0 :: l)) (Fin.tail f)
    have e : ∀ i : Fin h, (List.ofFn f).take ((i.succ : ℕ) + 1) =
        f 0 :: (List.ofFn (Fin.tail f)).take (i + 1) := by
      intro i; rw [List.ofFn_succ]; rfl
    have e0 : (List.ofFn f).take (((0 : Fin (h + 1)) : ℕ) + 1) = [f 0] := by
      rw [List.ofFn_succ]; simp
    refine ⟨fun i => ?_, fun H => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · intro hA _
        rw [e0] at hA
        simp [reward, hA]
      · intro hA hmin
        have h0 : ¬ A [f 0] := e0 ▸ hmin 0 (Fin.succ_pos i)
        have := key.1 i (e i ▸ hA) fun j hj => e j ▸ hmin j.succ (Fin.succ_lt_succ_iff.2 hj)
        simpa [reward, h0, Fin.tail] using this
    · have h0 : ¬ A [f 0] := e0 ▸ H 0
      have := key.2 fun i => e i ▸ H i.succ
      simpa [reward, h0] using this

/-! ### General facts on finite i.i.d. expectations -/
lemma Ex_succ (wt : β → ℝ) (h : ℕ) (g : (Fin (h + 1) → β) → ℝ) :
    Ex wt (h + 1) g = ∑ a, wt a * Ex wt h (fun f => g (Fin.cons a f)) := by
  unfold Ex
  rw [← (Fin.consEquiv (fun _ : Fin (h + 1) => β)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

/-! ### The hard instance -/

noncomputable def p (k : ℕ) : ℝ := (1 / 4) ^ k

/-- `P(X ≥ v i)`. -/
noncomputable def R (K i : ℕ) : ℝ := if i ≤ K then (1 / 4) ^ i else 0

/-- The value levels `0, 2, 4, 8, …`. -/
noncomputable def v (i : ℕ) : ℝ := if i = 0 then 0 else 2 ^ i

noncomputable def Z (K : ℕ) : ℝ := ∑ k ∈ Icc 1 K, (1 / 2 : ℝ) ^ k

/-- Mixture weights. -/
noncomputable def w (K k : ℕ) : ℝ := (1 / 2) ^ k / Z K

/-- Horizon law: a mixture of geometric laws, `μ n = P(H = n + 1)`. -/
noncomputable def mu (K n : ℕ) : ℝ := ∑ k ∈ Icc 1 K, w K k * p k * (1 - p k) ^ n

noncomputable def P (K : ℕ) (i : Fin (K + 1)) : ℝ := R K i - R K (i + 1)

noncomputable def val (K : ℕ) (i : Fin (K + 1)) : ℝ := v i

lemma p_pos (k : ℕ) : 0 < p k := by unfold p; positivity

lemma p_lt_one {k : ℕ} (hk : 1 ≤ k) : p k < 1 := by
  unfold p; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

lemma p_le_one (k : ℕ) : p k ≤ 1 := by
  unfold p; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma v_nonneg (i : ℕ) : 0 ≤ v i := by unfold v; split_ifs <;> positivity

lemma v_mono : Monotone v := by
  intro a b h
  unfold v
  split_ifs with h1 h2 h2
  · exact le_rfl
  · positivity
  · omega
  · exact pow_le_pow_right₀ one_le_two h

lemma R_succ_le (K i : ℕ) : R K (i + 1) ≤ R K i := by
  unfold R
  split_ifs with h1 h2
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · omega
  · positivity
  · exact le_rfl

lemma R_nonneg (K i : ℕ) : 0 ≤ R K i := by unfold R; split_ifs <;> positivity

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
  sum_pos (fun k _ => by positivity) ⟨1, mem_Icc.2 ⟨le_rfl, hK⟩⟩

lemma half_le_Z {K : ℕ} (hK : 1 ≤ K) : 1 / 2 ≤ Z K := by
  have := single_le_sum (f := fun k => (1 / 2 : ℝ) ^ k) (fun k _ => by positivity)
    (mem_Icc.2 ⟨le_rfl, hK⟩ : 1 ∈ Icc 1 K)
  simpa [Z] using this

lemma Z_le_one (K : ℕ) : Z K ≤ 1 := by
  have : ∀ n, Z n = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [Z]
    | succ n ih =>
      unfold Z at ih ⊢
      rw [sum_Icc_succ_top (by omega), ih, pow_succ]; ring
  rw [this]
  have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  linarith

lemma w_nonneg (K k : ℕ) : 0 ≤ w K k :=
  div_nonneg (by positivity) (sum_nonneg fun k _ => by positivity)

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
  refine ⟨1, mem_Icc.2 ⟨le_rfl, hK⟩, mul_pos (div_pos (by norm_num) (Z_pos hK)) (pow_pos ?_ n)⟩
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

/-! ### The gambler: a bound for every stopping rule -/

/-- Excess of the discounted value of one draw over the level `lam`. -/
noncomputable def g (K : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  ∑ a, P K a * max (surv (mu K) t * val K a - lam) 0

lemma sum_mu_le_surv {K : ℕ} (hK : 1 ≤ K) (s N : ℕ) :
    ∑ n ∈ range N, mu K (s + n) ≤ surv (mu K) s := by
  have h : Summable fun m => mu K (m + s) := (summable_nat_add_iff s).2 (hasSum_mu hK).summable
  simp only [Nat.add_comm s]
  exact h.sum_le_tsum _ fun m _ => mu_nonneg K _

/-- The key inequality: `E[S(τ) X_τ] ≤ lam + ∑ₜ E (S(t) X - lam)⁺` for every stopping rule. -/
lemma partial_le {K : ℕ} (hK : 1 ≤ K) (lam : ℝ) (hl : 0 ≤ lam) (N s : ℕ)
    (φ : List (Fin (K + 1)) → ℝ) (hφ : IsRule φ) :
    ∑ n ∈ range N, mu K (s + n) * Ex (P K) (n + 1) (reward (val K) (n + 1) φ) ≤
      lam + ∑ t ∈ range N, g K lam (s + t) := by
  induction N generalizing s φ with
  | zero => simpa using hl
  | succ N ih =>
    set G : (List (Fin (K + 1)) → ℝ) → ℕ → ℝ := fun ψ h => Ex (P K) h (reward (val K) h ψ)
      with hG
    have rec' : ∀ n, G φ (n + 1) =
        ∑ a, P K a * (φ [a] * val K a + (1 - φ [a]) * G (fun l => φ (a :: l)) n) := by
      intro n
      simp only [hG]
      rw [Ex_succ]
      refine sum_congr rfl fun a _ => ?_
      congr 1
      have one : ∑ f : Fin n → Fin (K + 1), ∏ t, P K (f t) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin n) b => P K b)]
        simp [sum_P]
      unfold Ex
      simp only [reward, Fin.cons_zero, Fin.tail_cons, mul_add]
      rw [sum_add_distrib, ← sum_mul, one, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun f _ => by ring
    set W := lam + ∑ t ∈ range N, g K lam (s + 1 + t) with hW
    have gnn : ∀ t, 0 ≤ g K lam t := fun t =>
      sum_nonneg fun a _ => mul_nonneg (P_nonneg K a) (le_max_right _ _)
    have lamW : lam ≤ W := le_add_of_nonneg_right (sum_nonneg fun t _ => gnn _)
    have tail : ∀ a, ∑ n ∈ range (N + 1), mu K (s + n) * G (fun l => φ (a :: l)) n ≤ W := by
      intro a
      rw [sum_range_succ']
      have z : G (fun l => φ (a :: l)) 0 = 0 := by simp [hG, Ex, reward]
      rw [z, mul_zero, add_zero]
      have := ih (s + 1) (fun l => φ (a :: l)) (fun l => hφ _)
      refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) this
      rw [show s + (n + 1) = s + 1 + n by omega]
    have expand : ∑ n ∈ range (N + 1), mu K (s + n) * G φ (n + 1) =
        ∑ a, P K a * (φ [a] * val K a * (∑ n ∈ range (N + 1), mu K (s + n)) +
          (1 - φ [a]) * ∑ n ∈ range (N + 1), mu K (s + n) * G (fun l => φ (a :: l)) n) := by
      simp only [rec', mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun n _ => by ring
    have rhs : lam + ∑ t ∈ range (N + 1), g K lam (s + t) = W + g K lam s := by
      rw [sum_range_succ', hW, add_zero, add_assoc]
      congr 2
      exact sum_congr rfl fun t _ => by rw [show s + (t + 1) = s + 1 + t by omega]
    change ∑ n ∈ range (N + 1), mu K (s + n) * G φ (n + 1) ≤ _
    rw [expand, rhs]
    have : W + g K lam s = ∑ a, P K a * (W + max (surv (mu K) s * val K a - lam) 0) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, sum_P, one_mul]
      rfl
    rw [this]
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (P_nonneg K a)
    obtain ⟨f0, f1⟩ := hφ [a]
    have va : 0 ≤ val K a := v_nonneg _
    have h1 := mul_le_mul_of_nonneg_left (sum_mu_le_surv hK s (N + 1)) (mul_nonneg f0 va)
    have h2 := mul_le_mul_of_nonneg_left (tail a) (sub_nonneg.2 f1)
    refine (add_le_add h1 h2).trans ?_
    have m0 := le_max_right (surv (mu K) s * val K a - lam) 0
    have m1 := le_max_left (surv (mu K) s * val K a - lam) 0
    have h3 : φ [a] * (surv (mu K) s * val K a - W) ≤
        φ [a] * max (surv (mu K) s * val K a - lam) 0 :=
      mul_le_mul_of_nonneg_left (by linarith) f0
    have h4 := mul_le_of_le_one_left m0 f1
    nlinarith

lemma excess_le (K : ℕ) (s lam : ℝ) (hs : 0 < s) (hl : 0 < lam) :
    ∑ a, P K a * max (s * val K a - lam) 0 ≤ 2 * s ^ 2 / lam := by
  have term : ∀ a : Fin (K + 1), P K a * max (s * val K a - lam) 0 ≤
      s * (if lam < s * 2 ^ (a : ℕ) then (1 / 2 : ℝ) ^ (a : ℕ) else 0) := by
    intro a
    have P0 := P_nonneg K a
    have PR : P K a ≤ (1 / 4) ^ (a : ℕ) := by
      unfold P
      have h1 : R K a ≤ (1 / 4) ^ (a : ℕ) := by
        unfold R; split_ifs
        · exact le_rfl
        · positivity
      linarith [R_nonneg K (a + 1)]
    have rhs0 : 0 ≤ s * (if lam < s * 2 ^ (a : ℕ) then (1 / 2 : ℝ) ^ (a : ℕ) else 0) :=
      mul_nonneg hs.le (by split_ifs <;> positivity)
    have va : val K a ≤ 2 ^ (a : ℕ) := by
      unfold val v; split_ifs
      · positivity
      · exact le_rfl
    have va0 : 0 ≤ val K a := v_nonneg _
    split_ifs with h
    · have m : max (s * val K a - lam) 0 ≤ s * 2 ^ (a : ℕ) :=
        max_le (by nlinarith [mul_le_mul_of_nonneg_left va hs.le]) (by positivity)
      refine (mul_le_mul PR m (le_max_right _ _) (by positivity)).trans (le_of_eq ?_)
      have : (1 / 4 : ℝ) ^ (a : ℕ) * 2 ^ (a : ℕ) = (1 / 2) ^ (a : ℕ) := by
        rw [← mul_pow]; norm_num
      rw [← this]; ring
    · have : max (s * val K a - lam) 0 = 0 :=
        max_eq_right (by nlinarith [mul_le_mul_of_nonneg_left va hs.le])
      rw [this]; simp
  have geo : ∑ i ∈ range (K + 1), (if lam < s * 2 ^ i then (1 / 2 : ℝ) ^ i else 0) ≤
      2 * s / lam := by
    by_cases hex : ∃ i : ℕ, lam < s * 2 ^ i
    swap
    · rw [sum_eq_zero fun i _ => ite_eq_right fun h => hex ⟨i, h⟩]
      positivity
    classical
    set j := Nat.find hex
    have hj : lam < s * 2 ^ j := Nat.find_spec hex
    have sub : ∑ i ∈ range (K + 1), (if lam < s * 2 ^ i then (1 / 2 : ℝ) ^ i else 0) ≤
        ∑ i ∈ Ico j (K + 1), (1 / 2 : ℝ) ^ i := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => by positivity
      rw [mem_filter, mem_range] at hi
      rw [mem_Ico]
      exact ⟨Nat.find_min' hex hi.2, hi.1⟩
    refine sub.trans ((geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_)
    have e : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
    have h1 : lam * (1 / 2) ^ j < s := by
      have := mul_lt_mul_of_pos_right hj (show (0 : ℝ) < (1 / 2) ^ j by positivity)
      rwa [show s * 2 ^ j * (1 / 2 : ℝ) ^ j = s by rw [mul_assoc, mul_comm (2 ^ j : ℝ), e, mul_one]]
        at this
    rw [div_le_div_iff₀ (by norm_num) hl]
    linarith
  refine (sum_le_sum fun a _ => term a).trans ?_
  rw [← mul_sum,
    Fin.sum_univ_eq_sum_range (fun i => if lam < s * 2 ^ i then (1 / 2 : ℝ) ^ i else 0)]
  refine (mul_le_mul_of_nonneg_left geo hs.le).trans (le_of_eq ?_)
  ring

lemma half_sum (n : ℕ) : ∑ l ∈ Icc 1 n, (1 / 2 : ℝ) ^ (n + 1 - l) = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have : ∑ l ∈ Icc 1 n, (1 / 2 : ℝ) ^ (n + 1 + 1 - l) =
        1 / 2 * ∑ l ∈ Icc 1 n, (1 / 2 : ℝ) ^ (n + 1 - l) := by
      rw [mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [mem_Icc] at hl
      rw [show n + 1 + 1 - l = (n + 1 - l) + 1 by omega, pow_succ]; ring
    rw [this, ih, show n + 1 + 1 - (n + 1) = 1 by omega, pow_succ]; ring

lemma double_sum_le (n : ℕ) :
    ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 n, (1 / 2 : ℝ) ^ ((k - l) + (l - k)) ≤ 3 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : ∑ l ∈ Icc 1 n, (1 / 2 : ℝ) ^ ((n + 1 - l) + (l - (n + 1))) ≤ 1 := by
      have : ∑ l ∈ Icc 1 n, (1 / 2 : ℝ) ^ ((n + 1 - l) + (l - (n + 1))) =
          ∑ l ∈ Icc 1 n, (1 / 2 : ℝ) ^ (n + 1 - l) := by
        refine sum_congr rfl fun l hl => ?_
        rw [mem_Icc] at hl
        rw [show l - (n + 1) = 0 by omega, add_zero]
      rw [this, half_sum]
      have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      linarith
    have b : ∑ k ∈ Icc 1 n, (1 / 2 : ℝ) ^ ((k - (n + 1)) + (n + 1 - k)) ≤ 1 := by
      simpa only [Nat.add_comm] using a
    have top : 1 ≤ n + 1 := by omega
    simp only [sum_Icc_succ_top top, sum_add_distrib, Nat.sub_self, add_zero, pow_zero]
    push_cast
    linarith

lemma sum_surv_sq_le {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    ∑ t ∈ range N, surv (mu K) t ^ 2 ≤ 12 * K := by
  have hZ := Z_pos hK
  have hs : HasSum (fun t => surv (mu K) t ^ 2)
      (∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 K, w K k * w K l * (1 - (1 - p k) * (1 - p l))⁻¹) := by
    have : (fun t => surv (mu K) t ^ 2) = fun t =>
        ∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 K, w K k * w K l * ((1 - p k) * (1 - p l)) ^ t := by
      funext t
      rw [surv_eq, sq, sum_mul_sum]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [mul_pow]; ring
    rw [this]
    refine hasSum_sum fun k hk => hasSum_sum fun l _ => HasSum.mul_left _ ?_
    refine hasSum_geometric_of_lt_one (mul_nonneg (q_nonneg k) (q_nonneg l)) ?_
    have := mul_le_of_le_one_right (q_nonneg k) (show 1 - p l ≤ 1 by linarith [p_pos l])
    exact this.trans_lt (q_lt k)
  refine (sum_le_hasSum _ (fun t _ => sq_nonneg _) hs).trans ?_
  have term : ∀ k ∈ Icc 1 K, ∀ l ∈ Icc 1 K,
      w K k * w K l * (1 - (1 - p k) * (1 - p l))⁻¹ ≤
        (1 / 2) ^ ((k - l) + (l - k)) / Z K ^ 2 := by
    intro k _ l _
    have main : ∀ a b : ℕ, a ≤ b →
        w K a * w K b * (1 - (1 - p a) * (1 - p b))⁻¹ ≤ (1 / 2) ^ (b - a) / Z K ^ 2 := by
      intro a b hab
      have le : p a ≤ 1 - (1 - p a) * (1 - p b) := by
        nlinarith [mul_nonneg (p_pos b).le (q_nonneg a)]
      refine (mul_le_mul_of_nonneg_left (inv_anti₀ (p_pos a) le)
        (mul_nonneg (w_nonneg K a) (w_nonneg K b))).trans (le_of_eq ?_)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have e : p a = (1 / 2) ^ a * (1 / 2) ^ a := by unfold p; rw [← mul_pow]; norm_num
      have h2 : ((1 : ℝ) / 2) ^ a ≠ 0 := by positivity
      rw [Nat.add_sub_cancel_left, e]
      unfold w
      rw [pow_add]
      field_simp
    rcases le_total k l with h | h
    · rw [show (k - l) + (l - k) = l - k by omega]
      exact main k l h
    · rw [show (k - l) + (l - k) = k - l by omega, mul_comm (w K k), mul_comm (1 - p k)]
      exact main l k h
  refine (sum_le_sum fun k hk => sum_le_sum fun l hl => term k hk l hl).trans ?_
  simp only [← sum_div]
  rw [div_le_iff₀ (pow_pos hZ 2)]
  have h4 : 1 / 4 ≤ Z K ^ 2 := by nlinarith [half_le_Z hK]
  have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 12 * K by positivity)
  linarith [double_sum_le K]

lemma v_le_top {K : ℕ} (a : Fin (K + 1)) : val K a ≤ v K :=
  v_mono (Nat.lt_succ_iff.1 a.isLt)

/-- **Every** stopping rule earns at most `25 √K`. -/
lemma gambler_le {K : ℕ} (hK : 1 ≤ K) (φ : List (Fin (K + 1)) → ℝ) (hφ : IsRule φ) :
    gambler (mu K) (P K) (val K) φ ≤ 25 * Real.sqrt K := by
  set lam := Real.sqrt K with hlam
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hl : 0 < lam := Real.sqrt_pos.2 hK0
  have sq' : lam ^ 2 = K := Real.sq_sqrt hK0.le
  have nonneg : ∀ (h : ℕ) (ψ : List (Fin (K + 1)) → ℝ), IsRule ψ → ∀ f,
      0 ≤ reward (val K) h ψ f := by
    intro h
    induction h with
    | zero => intro ψ _ f; simp [reward]
    | succ h ih =>
      intro ψ hψ f
      exact add_nonneg (mul_nonneg (hψ _).1 (v_nonneg _))
        (mul_nonneg (sub_nonneg.2 (hψ _).2) (ih _ (fun l => hψ _) _))
  refine Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (mu_nonneg K n)
    (sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun t _ => P_nonneg K _)
      (nonneg _ _ hφ _))) fun N => ?_
  have h := partial_le hK lam hl.le N 0 φ hφ
  simp only [zero_add] at h
  refine h.trans ?_
  have : ∑ t ∈ range N, g K lam t ≤ 24 * lam := by
    have h1 : ∑ t ∈ range N, g K lam t ≤ ∑ t ∈ range N, 2 * surv (mu K) t ^ 2 / lam :=
      sum_le_sum fun t _ => excess_le K _ _ (surv_pos hK t) hl
    refine h1.trans ?_
    rw [← sum_div, ← mul_sum, div_le_iff₀ hl]
    nlinarith [sum_surv_sq_le hK N]
  linarith

/-! ### The prophet -/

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

lemma Ex_best_ge (K h k : ℕ) (hh : 0 < h) (hk : k ≤ K) :
    v k * (1 - (1 - R K k) ^ h) ≤ Ex (P K) h (best (val K) h) := by
  have tot : ∑ f : Fin h → Fin (K + 1), ∏ t, P K (f t) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin h) a => P K a)]
    simp [sum_P]
  have low : ∑ f : Fin h → Fin (K + 1), (∏ t, P K (f t)) * (if ∀ t, (f t : ℕ) < k then 1 else 0) =
      (1 - R K k) ^ h := by
    have : ∀ f : Fin h → Fin (K + 1),
        (∏ t, P K (f t)) * (if ∀ t, (f t : ℕ) < k then 1 else 0) =
          ∏ t, (if (f t : ℕ) < k then P K (f t) else 0) := by
      intro f
      split_ifs with H
      · rw [mul_one]
        exact prod_congr rfl fun t _ => (ite_eq_left (H t)).symm
      · rw [mul_zero]
        obtain ⟨t, ht⟩ := not_forall.1 H
        exact (prod_eq_zero (mem_univ t) (ite_eq_right ht)).symm
    rw [sum_congr rfl fun f _ => this f,
      ← Fintype.prod_sum (fun (_ : Fin h) (a : Fin (K + 1)) => if (a : ℕ) < k then P K a else 0),
      sum_P_lt K k hk]
    simp
  have e : v k * (1 - (1 - R K k) ^ h) = ∑ f : Fin h → Fin (K + 1),
      (∏ t, P K (f t)) * (v k * (1 - if ∀ t, (f t : ℕ) < k then 1 else 0)) := by
    rw [← low]
    nth_rewrite 1 [← tot]
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun f _ => by ring
  rw [e]
  refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun t _ => P_nonneg K _)
  have bdd : BddAbove (Set.range fun t => val K (f t)) := Finite.bddAbove_range _
  split_ifs with H
  · rw [sub_self, mul_zero]
    exact le_ciSup_of_le bdd ⟨0, hh⟩ (v_nonneg _)
  · obtain ⟨t, ht⟩ := not_forall.1 H
    rw [sub_zero, mul_one]
    exact le_ciSup_of_le bdd t (v_mono (not_lt.1 ht))

lemma summable_prophet {K : ℕ} (hK : 1 ≤ K) :
    Summable fun n => mu K n * Ex (P K) (n + 1) (best (val K) (n + 1)) := by
  have tot : ∀ h, ∑ f : Fin h → Fin (K + 1), ∏ t, P K (f t) = 1 := fun h => by
    rw [← Fintype.prod_sum (fun (_ : Fin h) a => P K a)]
    simp [sum_P]
  have b0 : ∀ n (f : Fin (n + 1) → Fin (K + 1)), 0 ≤ best (val K) (n + 1) f := fun n f =>
    le_ciSup_of_le (Finite.bddAbove_range _) 0 (v_nonneg _)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mu_nonneg K n)
    (sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun t _ => P_nonneg K _) (b0 n f)))
    (fun n => mul_le_mul_of_nonneg_left ?_ (mu_nonneg K n))
    ((hasSum_mu hK).summable.mul_right (v K))
  refine (sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
    (show best (val K) (n + 1) f ≤ v K from ciSup_le fun t => v_le_top _)
    (prod_nonneg fun t _ => P_nonneg K _)).trans (le_of_eq ?_)
  rw [← sum_mul, tot, one_mul]

lemma le_prophet {K : ℕ} (hK : 1 ≤ K) : (K : ℝ) / 2 ≤ prophet (mu K) (P K) (val K) := by
  have hZ := Z_pos hK
  have comp : ∀ k ∈ Icc 1 K, HasSum
      (fun n => w K k * p k * (1 - p k) ^ n * (v k * (1 - (1 - p k) ^ (n + 1))))
      (w K k * v k / (2 - p k)) := by
    intro k hk
    have hp := p_pos k
    have q0 := q_nonneg k
    have q1 := q_lt k
    have q2 : (1 - p k) * (1 - p k) < 1 := (mul_le_of_le_one_right q0 q1.le).trans_lt q1
    have h1 := hasSum_geometric_of_lt_one q0 q1
    have h2 := (hasSum_geometric_of_lt_one (mul_nonneg q0 q0) q2).mul_left (1 - p k)
    have h3 := (h1.sub h2).mul_left (w K k * p k * v k)
    have d : 2 - p k ≠ 0 := by linarith [p_le_one k]
    have e : w K k * p k * v k *
        ((1 - (1 - p k))⁻¹ - (1 - p k) * (1 - (1 - p k) * (1 - p k))⁻¹) =
        w K k * v k / (2 - p k) := by
      have d2 : 1 - (1 - p k) * (1 - p k) = p k * (2 - p k) := by ring
      rw [sub_sub_cancel, d2]
      have := hp.ne'
      field_simp
      ring
    rw [e] at h3
    have f : (fun n => w K k * p k * (1 - p k) ^ n * (v k * (1 - (1 - p k) ^ (n + 1)))) =
        fun n => w K k * p k * v k *
          ((1 - p k) ^ n - (1 - p k) * ((1 - p k) * (1 - p k)) ^ n) := by
      funext n
      rw [pow_succ, mul_pow]; ring
    rw [f]; exact h3
  have le : ∑ k ∈ Icc 1 K, w K k * v k / (2 - p k) ≤ prophet (mu K) (P K) (val K) := by
    refine hasSum_le (fun n => ?_) (hasSum_sum comp) (summable_prophet hK).hasSum
    unfold mu
    rw [sum_mul]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg (w_nonneg K k) (p_pos k).le) (pow_nonneg (q_nonneg k) n))
    rw [mem_Icc] at hk
    have hR : R K k = p k := by unfold R p; rw [ite_eq_left hk.2]
    rw [← hR]
    exact Ex_best_ge K (n + 1) k (by omega) hk.2
  refine le_trans ?_ le
  have : ∀ k ∈ Icc 1 K, (1 : ℝ) / 2 ≤ w K k * v k / (2 - p k) := by
    intro k hk
    rw [mem_Icc] at hk
    have hv : v k = 2 ^ k := by unfold v; rw [ite_eq_right (by omega)]
    have e : w K k * v k = 1 / Z K := by
      unfold w
      rw [hv, div_mul_eq_mul_div, ← mul_pow]; norm_num
    have d : 0 < 2 - p k := by linarith [p_le_one k]
    rw [e, div_div, div_le_div_iff₀ two_pos (mul_pos hZ d)]
    nlinarith [mul_le_mul_of_nonneg_right (Z_le_one K) d.le, p_pos k]
  refine le_trans (le_of_eq ?_) (sum_le_sum this)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

/-! ### Main theorem -/

/-- **No constant-approximation exists on the DHR class, for any stopping rule.** For every
`c > 0` there are a horizon `H` with decreasing hazard rate and finite mean and a finitely
supported nonnegative value distribution such that every non-anticipating stopping rule,
adaptive and randomised ones included, earns less than `c` times the prophet. -/
theorem no_constant_stopping_rule_on_DHR (c : ℝ) (hc : 0 < c) :
    ∃ (m : ℕ) (μ : ℕ → ℝ) (P val : Fin m → ℝ),
      (∀ n, 0 ≤ μ n) ∧ HasSum μ 1 ∧ (Summable fun n : ℕ => ((n : ℝ) + 1) * μ n) ∧
      (∀ n, 0 < surv μ n) ∧ IsDHR μ ∧
      (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ x, 0 ≤ val x) ∧
      0 < prophet μ P val ∧
      ∀ φ : List (Fin m) → ℝ, IsRule φ → gambler μ P val φ < c * prophet μ P val := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((50 / c) ^ 2 + 1)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < K := lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hK
    exact_mod_cast this.le
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hpro := le_prophet hK1
  have pos : 0 < prophet (mu K) (P K) (val K) := lt_of_lt_of_le (by positivity) hpro
  refine ⟨K + 1, mu K, P K, val K, mu_nonneg K, hasSum_mu hK1, summable_mean K, surv_pos hK1,
    isDHR_mu hK1, P_nonneg K, sum_P K, fun x => v_nonneg _, pos, fun φ hφ => ?_⟩
  refine lt_of_le_of_lt (gambler_le hK1 φ hφ) (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left hpro hc.le))
  have hs : 50 / c < Real.sqrt K := by
    rw [Real.lt_sqrt (by positivity)]
    linarith
  rw [div_lt_iff₀ hc] at hs
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK0.le
  have := mul_lt_mul_of_pos_right hs (Real.sqrt_pos.2 hK0)
  rw [mul_right_comm, hsq] at this
  linarith

/-! ### Non-vacuity: a concrete instance with a rule that earns a positive amount -/

example : IsDHR (mu 2) ∧ HasSum (mu 2) 1 ∧ 0 < prophet (mu 2) (P 2) (val 2) ∧
    IsRule (fun _ : List (Fin 3) => (1 : ℝ)) ∧
    0 < gambler (mu 2) (P 2) (val 2) (fun _ => 1) := by
  refine ⟨isDHR_mu (by norm_num), hasSum_mu (by norm_num),
    lt_of_lt_of_le (by norm_num) (le_prophet (K := 2) (by norm_num)),
    fun _ => by norm_num, ?_⟩
  have one : ∀ n, Ex (P 2) (n + 1) (reward (val 2) (n + 1) fun _ => 1) =
      ∑ a, P 2 a * val 2 a := by
    intro n
    rw [Ex_succ]
    refine sum_congr rfl fun a _ => ?_
    congr 1
    unfold Ex
    simp only [reward, Fin.cons_zero, sub_self, zero_mul, add_zero, one_mul]
    rw [← sum_mul, ← Fintype.prod_sum (fun (_ : Fin n) b => P 2 b)]
    simp [sum_P]
  have h := ((hasSum_mu (K := 2) (by norm_num)).mul_right (∑ a, P 2 a * val 2 a)).tsum_eq
  unfold gambler
  simp only [one]
  rw [h, one_mul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [P, val, R, v]

#print axioms no_constant_stopping_rule_on_DHR
#print axioms reward_det

end DHRAll
