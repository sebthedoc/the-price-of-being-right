import Mathlib

/-!
# Pay-as-bid with K ≥ 2 identical items: the usual no-regret play is never unique

`N > K` bidders with unit demand, types independent uniform on (0,1), value `v type`, `v`
continuous and strictly increasing on [0,1], `v 0 ≥ 0`; the `K` highest bids win and pay their own
bids, ties split evenly.  Main theorem: `Gen.not_unique`.

The second play: a fixed cap `a` close to 1.  With probability `1 - ε` everybody bids the usual
equilibrium bid `beta type`; with probability `ε · wt k` (six values of `k`) types up to `a` bid
`beta type` and types above `a` all bid the price `pr k = beta a + (2/3 - mu k) · w1 · (1 - Q a)`,
`w1 = v 1 - beta 1`.

Parts: binomial facts, behaviour near the top, the equilibrium bid, the loss of a fixed bid, the
cap and the prices, the estimate near the own bid (`near`); then the model, the probabilities and
the theorem.  `K ≥ 2` (rather than `K ≥ 1`) is used only for the field `Cap.share`, proved in
`exists_cap` from `1/(K+1) ≤ 1/3`.
-/

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Gen

section Analysis

/-! ### The binomial law of the number of rivals above a level -/

/-- Probability that exactly `m` of `n` uniform types exceed `y`. -/
noncomputable def pm (n m : ℕ) (y : ℝ) : ℝ := (n.choose m : ℝ) * (1 - y)^m * y^(n - m)
/-- Probability that fewer than `K` of `n` uniform types exceed `y`. -/
noncomputable def Q (n K : ℕ) (y : ℝ) : ℝ := ∑ m ∈ Finset.range K, pm n m y
/-- The density of `Q`. -/
noncomputable def dQ (n K : ℕ) (y : ℝ) : ℝ := (K:ℝ) * (n.choose K : ℝ) * (1 - y)^(K-1) * y^(n-K)

lemma pm_nonneg (n m : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 ≤ pm n m y := by
  have : 0 ≤ 1 - y := by linarith
  unfold pm; positivity

lemma sum_pm (n : ℕ) (y : ℝ) : ∑ m ∈ Finset.range (n+1), pm n m y = 1 := by
  have h := add_pow (1 - y) y n
  rw [sub_add_cancel, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun m _ => by unfold pm; ring

lemma Q_deriv (n K : ℕ) (hK : K ≤ n) (y : ℝ) : HasDerivAt (Q n K) (dQ n K y) y := by
  induction K with
  | zero =>
    have e : Q n 0 = fun _ => 0 := by funext x; simp [Q]
    rw [e]; simpa [dQ] using hasDerivAt_const y (0:ℝ)
  | succ K ih =>
    have e : Q n (K+1) = fun x => Q n K x + pm n K x := by
      funext x; simp [Q, Finset.sum_range_succ]
    rw [e]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) y := (hasDerivAt_id y).const_sub 1
    have h2 := ((h1.fun_pow K).const_mul (n.choose K : ℝ)).mul (hasDerivAt_pow (n-K) y)
    refine ((ih (by omega)).add h2).congr_deriv ?_
    have c : ((n.choose (K+1) : ℕ) : ℝ) * ((K:ℝ)+1) = (n.choose K : ℝ) * ((n:ℝ) - K) := by
      have := Nat.choose_succ_right_eq n K
      have h := congrArg (fun k : ℕ => (k:ℝ)) this
      push_cast [Nat.cast_sub (show K ≤ n by omega)] at h
      exact h
    have e1 : n - (K+1) = n - K - 1 := by omega
    unfold dQ
    rw [e1, Nat.add_sub_cancel, Nat.cast_sub (show K ≤ n by omega)]
    push_cast
    linear_combination (-(1-y)^K * y^(n-K-1)) * c

lemma dQ_nonneg (n K : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 ≤ dQ n K y := by
  have : 0 ≤ 1 - y := by linarith
  unfold dQ; positivity

lemma dQ_pos {n K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    0 < dQ n K y := by
  have : 0 < 1 - y := by linarith
  have c : (0:ℝ) < n.choose K := by exact_mod_cast Nat.choose_pos hK
  have k : (0:ℝ) < K := by exact_mod_cast hK1
  unfold dQ; positivity

lemma dQ_cont (n K : ℕ) : Continuous (dQ n K) := by unfold dQ; fun_prop

lemma Q_cont (n K : ℕ) : Continuous (Q n K) := by
  unfold Q pm; exact continuous_finsetSum _ fun m _ => by fun_prop

lemma Q_int (n K : ℕ) (hK : K ≤ n) (a b : ℝ) : ∫ y in a..b, dQ n K y = Q n K b - Q n K a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => Q_deriv n K hK y)
    ((dQ_cont n K).intervalIntegrable _ _)

lemma Q_zero {n K : ℕ} (hK : K ≤ n) : Q n K 0 = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  have : n - m ≠ 0 := by have := Finset.mem_range.1 hm; omega
  simp [pm, zero_pow this]

lemma Q_one {n K : ℕ} (hK : 1 ≤ K) : Q n K 1 = 1 := by
  unfold Q
  rw [Finset.sum_eq_single 0]
  · simp [pm]
  · intro m _ hm; simp [pm, zero_pow hm]
  · intro h; exact absurd (Finset.mem_range.2 hK) h

lemma Q_strict {n K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) : StrictMonoOn (Q n K) (Icc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (Q_cont n K).continuousOn
    (fun y _ => (Q_deriv n K hK y).hasDerivWithinAt) fun y hy => ?_
  rw [interior_Icc] at hy
  exact dQ_pos hK1 hK hy.1 hy.2

/-! ### Behaviour near the top -/

/-- Chance to get one of `K` items when tied with the rivals above `a`. -/
noncomputable def sh (n K : ℕ) (a : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n+1), pm n m a * min 1 ((K:ℝ) / ((m:ℝ)+1))

noncomputable def E1 (n K : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico K (n+1), (n.choose m : ℝ) * x^(m-K) * (1-x)^(n-m)
noncomputable def E2 (n K : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico K (n+1), (n.choose m : ℝ) * x^(m-K) * (1-x)^(n-m) * (1 - (K:ℝ) / ((m:ℝ)+1))

lemma D_eq {n K : ℕ} (hK : K ≤ n) (a : ℝ) : 1 - Q n K a = (1-a)^K * E1 n K (1-a) := by
  have h := Finset.sum_range_add_sum_Ico (fun m => pm n m a) (show K ≤ n+1 by omega)
  rw [sum_pm] at h
  have e : 1 - Q n K a = ∑ m ∈ Finset.Ico K (n+1), pm n m a := by unfold Q; linarith
  rw [e, E1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (Finset.mem_Ico.1 hm).1
  have p : (1-a)^K * (1-a)^(m-K) = (1-a)^m := by rw [← pow_add]; congr 1; omega
  unfold pm
  rw [sub_sub_cancel]
  linear_combination (-(n.choose m : ℝ) * a^(n-m)) * p

lemma S_eq {n K : ℕ} (hK : K ≤ n) (a : ℝ) : 1 - sh n K a = (1-a)^K * E2 n K (1-a) := by
  have e : 1 - sh n K a = ∑ m ∈ Finset.range (n+1),
      pm n m a * (1 - min 1 ((K:ℝ) / ((m:ℝ)+1))) := by
    unfold sh
    rw [show (1:ℝ) - _ = ∑ m ∈ Finset.range (n+1), pm n m a
      - ∑ m ∈ Finset.range (n+1), pm n m a * min 1 ((K:ℝ) / ((m:ℝ)+1)) by rw [sum_pm],
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have z : ∑ m ∈ Finset.range K, pm n m a * (1 - min 1 ((K:ℝ) / ((m:ℝ)+1))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have h : (m:ℝ)+1 ≤ K := by exact_mod_cast Finset.mem_range.1 hm
    rw [min_eq_left ((le_div_iff₀ (by positivity)).2 (by linarith)), sub_self, mul_zero]
  rw [e, ← Finset.sum_range_add_sum_Ico _ (show K ≤ n+1 by omega), z, zero_add, E2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (Finset.mem_Ico.1 hm).1
  have p : (1-a)^K * (1-a)^(m-K) = (1-a)^m := by rw [← pow_add]; congr 1; omega
  have h : (K:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show K ≤ m+1 by omega)
  rw [min_eq_right ((div_le_one (by positivity)).2 h)]
  unfold pm
  rw [sub_sub_cancel]
  linear_combination (-(n.choose m : ℝ) * a^(n-m) * (1 - (K:ℝ)/((m:ℝ)+1))) * p

lemma E_zero {n K : ℕ} (hK : K ≤ n) : E1 n K 0 = n.choose K ∧
    E2 n K 0 = (n.choose K : ℝ) * (1 - (K:ℝ)/((K:ℝ)+1)) := by
  have m : K ∈ Finset.Ico K (n+1) := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  have z : ∀ l ∈ Finset.Ico K (n+1), l ≠ K → (0:ℝ)^(l-K) = 0 := fun l hl h =>
    zero_pow (by have := (Finset.mem_Ico.1 hl).1; omega)
  constructor
  · unfold E1
    rw [Finset.sum_eq_single_of_mem K m fun l hl h => by rw [z l hl h]; ring]
    simp
  · unfold E2
    rw [Finset.sum_eq_single_of_mem K m fun l hl h => by rw [z l hl h]; ring]
    simp

/-- `(1 - share)/(1 - Q)` tends to `1/(K+1)`. -/
lemma ratio_lim {n K : ℕ} (hK : K ≤ n) :
    Tendsto (fun a => E2 n K (1-a) / E1 n K (1-a)) (𝓝 1) (𝓝 (1/((K:ℝ)+1))) := by
  have c : (0:ℝ) < n.choose K := by exact_mod_cast Nat.choose_pos hK
  have h1 : Continuous (E1 n K) := by
    unfold E1; exact continuous_finsetSum _ fun m _ => by fun_prop
  have h2 : Continuous (E2 n K) := by
    unfold E2; exact continuous_finsetSum _ fun m _ => by fun_prop
  have g : Tendsto (fun a : ℝ => 1 - a) (𝓝 1) (𝓝 0) := by
    have := (show Continuous (fun a : ℝ => 1 - a) by fun_prop).tendsto 1
    simpa using this
  have t := ((h2.tendsto 0).comp g).div ((h1.tendsto 0).comp g) (by rw [(E_zero hK).1]; exact c.ne')
  have e : E2 n K 0 / E1 n K 0 = 1/((K:ℝ)+1) := by
    rw [(E_zero hK).1, (E_zero hK).2]
    have : (K:ℝ)+1 ≠ 0 := by positivity
    field_simp; ring
  rw [e] at t; exact t

/-! ### The usual equilibrium bid -/

noncomputable def Iv (n K : ℕ) (v : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y in (0:ℝ)..t, v y * dQ n K y

/-- `beta t = (1/Q t) ∫₀ᵗ v dQ`, `beta 0 = v 0`. -/
noncomputable def beta (n K : ℕ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then v 0 else Iv n K v t / Q n K t

/-- The standing assumptions. -/
structure Law (n K : ℕ) (v : ℝ → ℝ) : Prop where
  hK : 2 ≤ K
  hKn : K ≤ n
  cont : ContinuousOn v (Icc 0 1)
  mono : StrictMonoOn v (Icc 0 1)
  h0 : 0 ≤ v 0

variable {n K : ℕ} {v : ℝ → ℝ} (H : Law n K v)
include H

lemma Law.hK1 : 1 ≤ K := le_trans one_le_two H.hK

lemma int_v {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (c : ℝ) :
    IntervalIntegrable (fun y => (v y - c) * dQ n K y) volume a b :=
  (((H.cont.sub continuousOn_const).mul (dQ_cont n K).continuousOn).mono
    (uIcc_subset_Icc ha hb)).intervalIntegrable

lemma int_v0 {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun y => v y * dQ n K y) volume a b := by
  simpa using int_v H ha hb 0

lemma int_vc {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (c : ℝ) :
    ∫ y in a..b, (v y - c) * dQ n K y
      = Iv n K v b - Iv n K v a - c * (Q n K b - Q n K a) := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  unfold Iv
  rw [intervalIntegral.integral_interval_sub_left (int_v0 H z hb) (int_v0 H z ha),
    ← Q_int n K H.hKn, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (int_v0 H ha hb)
      (show IntervalIntegrable (fun y => c * dQ n K y) volume a b from
        ((dQ_cont n K).const_mul c).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun y _ => by ring

lemma Q_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 0 < Q n K t := by
  have := Q_strict H.hK1 H.hKn ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h1⟩ h0
  rwa [Q_zero H.hKn] at this

lemma Q_mono {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h : s ≤ t) :
    Q n K s ≤ Q n K t := (Q_strict H.hK1 H.hKn).monotoneOn hs ht h

lemma Q_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Q n K t ∈ Icc (0:ℝ) 1 := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have a := Q_mono H z ht ht.1
  have b := Q_mono H ht o ht.2
  rw [Q_zero H.hKn] at a
  rw [Q_one H.hK1] at b
  exact ⟨a, b⟩

lemma betaQ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : beta n K v t * Q n K t = Iv n K v t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; simp [Iv, Q_zero H.hKn]
  · rw [beta, ite_eq_right (not_le.2 h), div_mul_cancel₀ _ (Q_pos H h ht.2).ne']

/-- The identity behind all estimates. -/
lemma beta_diff {a t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (beta n K v t - beta n K v a) * Q n K t
      = ∫ y in a..t, (v y - beta n K v a) * dQ n K y := by
  rw [int_vc H ha ht, ← betaQ H ht, ← betaQ H ha]; ring

lemma v_le {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (h : a ≤ b) : v a ≤ v b :=
  H.mono.monotoneOn ha hb h

lemma beta_bounds {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : v 0 ≤ beta n K v t ∧ beta n K v t < v t := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ti : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have q := Q_pos H ht.1 ht.2
  have e := betaQ H ti
  have i0 : Iv n K v 0 = 0 := by simp [Iv]
  constructor
  · have h : 0 ≤ ∫ y in (0:ℝ)..t, (v y - v 0) * dQ n K y := by
      refine intervalIntegral.integral_nonneg ht.1.le fun y hy => ?_
      have yi : y ∈ Icc (0:ℝ) 1 := ⟨hy.1, hy.2.trans ht.2⟩
      exact mul_nonneg (sub_nonneg.2 (v_le H z yi hy.1)) (dQ_nonneg n K yi.1 yi.2)
    rw [int_vc H z ti, i0, Q_zero H.hKn, ← e] at h
    exact le_of_mul_le_mul_right (by linarith) q
  · have h : 0 < ∫ y in (0:ℝ)..t, (v t - v y) * dQ n K y := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun y hy => ?_) ht.1
      · refine ((int_v H z ti (v t)).neg).congr fun y _ => ?_
        simp only [Pi.neg_apply]; ring
      · have yi : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le, hy.2.le.trans ht.2⟩
        exact mul_pos (sub_pos.2 (H.mono yi ti hy.2))
          (dQ_pos H.hK1 H.hKn hy.1 (hy.2.trans_le ht.2))
    have e2 : ∫ y in (0:ℝ)..t, (v t - v y) * dQ n K y
        = -∫ y in (0:ℝ)..t, (v y - v t) * dQ n K y := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [e2, int_vc H z ti, i0, Q_zero H.hKn, ← e] at h
    exact lt_of_mul_lt_mul_right (by linarith) q.le

lemma beta_zero : beta n K v 0 = v 0 := by simp [beta]

lemma beta_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : v 0 ≤ beta n K v t ∧ beta n K v t ≤ v t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; rw [beta_zero H]; exact ⟨le_rfl, le_rfl⟩
  · have := beta_bounds H ⟨h, ht.2⟩; exact ⟨this.1, this.2.le⟩

lemma beta_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ beta n K v t := H.h0.trans (beta_mem H ht).1

lemma beta_strict : StrictMonoOn (beta n K v) (Icc 0 1) := by
  intro a ha t ht hat
  have q := Q_pos H (lt_of_le_of_lt ha.1 hat) ht.2
  have h : 0 < ∫ y in a..t, (v y - beta n K v a) * dQ n K y := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (int_v H ha ht _) (fun y hy => ?_) hat
    have yi : y ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hy.1.le, hy.2.le.trans ht.2⟩
    exact mul_pos (sub_pos.2 ((beta_mem H ha).2.trans_lt (H.mono ha yi hy.1)))
      (dQ_pos H.hK1 H.hKn (lt_of_le_of_lt ha.1 hy.1) (hy.2.trans_le ht.2))
  rw [← beta_diff H ha ht] at h
  exact sub_pos.1 (pos_of_mul_pos_left h q.le)

lemma Iv_cont : ContinuousOn (Iv n K v) (Icc 0 1) := by
  have h : IntegrableOn (fun y => v y * dQ n K y) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (H.cont.mul (dQ_cont n K).continuousOn).integrableOn_Icc
  have := intervalIntegral.continuousOn_primitive_interval h
  rwa [uIcc_of_le zero_le_one] at this

lemma beta_cont : ContinuousOn (beta n K v) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    have hv : Tendsto v (𝓝[Icc 0 1] 0) (𝓝 (v 0)) := H.cont 0 ht
    have c : Tendsto (beta n K v) (𝓝[Icc 0 1] 0) (𝓝 (v 0)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy using (beta_mem H hy).1
      · filter_upwards [self_mem_nhdsWithin] with y hy using (beta_mem H hy).2
    unfold ContinuousWithinAt
    rwa [beta_zero H]
  · have q := (Q_pos H h ht.2).ne'
    have c := (Iv_cont H t ht).div (Q_cont n K).continuousWithinAt q
    refine c.congr_of_eventuallyEq ?_ (by simp [beta, not_le.2 h])
    have : ∀ᶠ y in 𝓝[Icc 0 1] t, 0 < y := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)
    filter_upwards [this] with y hy
    simp [beta, not_le.2 hy]

/-! ### The loss of a fixed bid in the usual round -/

/-- Loss of type `t` from bidding `beta z`. -/
noncomputable def Lo (n K : ℕ) (v : ℝ → ℝ) (t z : ℝ) : ℝ :=
  (v t - beta n K v t) * Q n K t - (v t - beta n K v z) * Q n K z

lemma Lo_int {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    Lo n K v t z = ∫ y in t..z, (v y - v t) * dQ n K y := by
  rw [int_vc H ht hz, ← betaQ H ht, ← betaQ H hz]; unfold Lo; ring

/-- The loss grows when the bid moves away. -/
lemma Lo_up {t z z' : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (hz' : z' ∈ Icc (0:ℝ) 1)
    (h1 : t ≤ z') (h2 : z' ≤ z) : Lo n K v t z' ≤ Lo n K v t z := by
  have e : Lo n K v t z - Lo n K v t z' = ∫ y in z'..z, (v y - v t) * dQ n K y := by
    rw [Lo_int H ht hz, Lo_int H ht hz',
      intervalIntegral.integral_interval_sub_left (int_v H ht hz _) (int_v H ht hz' _)]
  have : 0 ≤ ∫ y in z'..z, (v y - v t) * dQ n K y := by
    refine intervalIntegral.integral_nonneg h2 fun y hy => ?_
    have yi : y ∈ Icc (0:ℝ) 1 := ⟨hz'.1.trans hy.1, hy.2.trans hz.2⟩
    exact mul_nonneg (sub_nonneg.2 (v_le H ht yi (h1.trans hy.1))) (dQ_nonneg n K yi.1 yi.2)
  linarith

lemma Lo_down {t z z' : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (hz' : z' ∈ Icc (0:ℝ) 1)
    (h1 : z ≤ z') (h2 : z' ≤ t) : Lo n K v t z' ≤ Lo n K v t z := by
  have e : Lo n K v t z - Lo n K v t z' = ∫ y in z..z', (v t - v y) * dQ n K y := by
    have s : ∀ a b : ℝ, ∫ y in a..b, (v t - v y) * dQ n K y
        = -∫ y in a..b, (v y - v t) * dQ n K y := fun a b => by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [s, Lo_int H ht hz, Lo_int H ht hz',
      intervalIntegral.integral_interval_sub_left (int_v H ht hz _) (int_v H ht hz' _),
      intervalIntegral.integral_symm]
  have : 0 ≤ ∫ y in z..z', (v t - v y) * dQ n K y := by
    refine intervalIntegral.integral_nonneg h1 fun y hy => ?_
    have yi : y ∈ Icc (0:ℝ) 1 := ⟨hz.1.trans hy.1, hy.2.trans hz'.2⟩
    exact mul_nonneg (sub_nonneg.2 (v_le H yi ht (hy.2.trans h2))) (dQ_nonneg n K yi.1 yi.2)
  linarith

lemma Lo_nonneg {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ Lo n K v t z := by
  have e : Lo n K v t t = 0 := by simp [Lo]
  rcases le_total t z with h | h
  · exact e ▸ Lo_up H ht hz ht le_rfl h
  · exact e ▸ Lo_down H ht hz ht h le_rfl

lemma Lo_pos {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (h : t ≠ z) :
    0 < Lo n K v t z := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Lo_int H ht hz]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (int_v H ht hz _) (fun y hy => ?_) h
    have yi : y ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hy.1.le, hy.2.le.trans hz.2⟩
    exact mul_pos (sub_pos.2 (H.mono ht yi hy.1))
      (dQ_pos H.hK1 H.hKn (lt_of_le_of_lt ht.1 hy.1) (hy.2.trans_le hz.2))
  · have e : Lo n K v t z = ∫ y in z..t, (v t - v y) * dQ n K y := by
      rw [Lo_int H ht hz, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [e]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun y hy => ?_) h
    · refine ((int_v H hz ht (v t)).neg).congr fun y _ => ?_
      simp only [Pi.neg_apply]; ring
    · have yi : y ∈ Icc (0:ℝ) 1 := ⟨hz.1.trans hy.1.le, hy.2.le.trans ht.2⟩
      exact mul_pos (sub_pos.2 (H.mono yi ht hy.2))
        (dQ_pos H.hK1 H.hKn (lt_of_le_of_lt hz.1 hy.1) (hy.2.trans_le ht.2))

/-- Types above `a` lose a fixed amount from any bid `beta z` with `|z - t| ≥ h`. -/
lemma Lo_far {a h : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hh : 0 < h) (hha : h < a) (hh1 : h ≤ 1 - a) :
    ∃ m > 0, ∀ t ∈ Icc a 1, ∀ z ∈ Icc (0:ℝ) 1, h ≤ |z - t| → m ≤ Lo n K v t z := by
  have cont : ∀ (S : Set ℝ) (g : ℝ → ℝ), S ⊆ Icc 0 1 → ContinuousOn g S →
      MapsTo g S (Icc 0 1) → ContinuousOn (fun t => Lo n K v t (g t)) S := by
    intro S g hS hg hm
    have c1 := H.cont.mono hS
    have c2 := (beta_cont H).mono hS
    have c3 := (beta_cont H).comp hg hm
    have c4 := (Q_cont n K).comp_continuousOn hg
    exact ((c1.sub c2).mul (Q_cont n K).continuousOn).sub ((c1.sub c3).mul c4)
  have s1 : Icc a 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.1.le le_rfl
  have s2 : Icc a (1-h) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.1.le (by linarith)
  have d : MapsTo (fun t => t - h) (Icc a 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have u : MapsTo (fun t => t + h) (Icc a (1-h)) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1, ha.1], by linarith [ht.2]⟩
  have ne1 : (Icc a 1).Nonempty := nonempty_Icc.2 ha.2.le
  have ne2 : (Icc a (1-h)).Nonempty := nonempty_Icc.2 (by linarith)
  obtain ⟨x1, hx1, m1⟩ := isCompact_Icc.exists_isMinOn ne1
    (cont _ _ s1 (by fun_prop) d)
  obtain ⟨x2, hx2, m2⟩ := isCompact_Icc.exists_isMinOn ne2
    (cont _ _ s2 (by fun_prop) u)
  have p1 : 0 < Lo n K v x1 (x1 - h) := Lo_pos H (s1 hx1) (d hx1) (by intro e; linarith)
  have p2 : 0 < Lo n K v x2 (x2 + h) := Lo_pos H (s2 hx2) (u hx2) (by intro e; linarith)
  refine ⟨_, lt_min p1 p2, fun t ht z hz hzt => ?_⟩
  rcases le_abs.1 hzt with c | c
  · have t2 : t ∈ Icc a (1-h) := ⟨ht.1, by linarith [hz.2]⟩
    exact (min_le_right _ _).trans ((isMinOn_iff.1 m2 t t2).trans
      (Lo_up H (s1 ht) hz (u t2) (by linarith) (by linarith)))
  · exact (min_le_left _ _).trans ((isMinOn_iff.1 m1 t ht).trans
      (Lo_down H (s1 ht) hz (d ht) (by linarith) (by linarith)))

/-! ### The cap and the prices -/

noncomputable def w1 (n K : ℕ) (v : ℝ → ℝ) : ℝ := v 1 - beta n K v 1

lemma w1_pos : 0 < w1 n K v :=
  sub_pos.2 (beta_bounds H ⟨zero_lt_one, le_rfl⟩).2

/-- Everything needed from the cap `a` being close to the top. -/
structure Cap (n K : ℕ) (v : ℝ → ℝ) (a : ℝ) : Prop where
  mem : a ∈ Ioo (1/2 : ℝ) 1
  small : 1 - Q n K a ≤ 1/1000
  lo : w1 n K v * (999/1000) ≤ v a - beta n K v a
  hi : v 1 - beta n K v a ≤ w1 n K v * (1001/1000)
  share : 1 - sh n K a ≤ (1 - Q n K a) * (1/3 + 1/1000)

lemma exists_cap : ∃ a, Cap n K v a := by
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have le : 𝓝[<] (1:ℝ) ≤ 𝓝[Icc 0 1] 1 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
  have tv : Tendsto v (𝓝[<] 1) (𝓝 (v 1)) := (H.cont 1 o).mono_left le
  have tb : Tendsto (beta n K v) (𝓝[<] 1) (𝓝 (beta n K v 1)) :=
    (beta_cont H 1 o).mono_left le
  have tq : Tendsto (Q n K) (𝓝[<] 1) (𝓝 1) := by
    have := ((Q_cont n K).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [Q_one H.hK1] at this
  have w := w1_pos H
  have h1 : ∀ᶠ a in 𝓝[<] (1:ℝ), a ∈ Ioo (1/2 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have h2 : ∀ᶠ a in 𝓝[<] (1:ℝ), 999/1000 < Q n K a := tq.eventually (lt_mem_nhds (by norm_num))
  have h3 : ∀ᶠ a in 𝓝[<] (1:ℝ), w1 n K v * (999/1000) < v a - beta n K v a :=
    (tv.sub tb).eventually (lt_mem_nhds (by unfold w1 at w ⊢; linarith))
  have h4 : ∀ᶠ a in 𝓝[<] (1:ℝ), v 1 - beta n K v a < w1 n K v * (1001/1000) :=
    (tendsto_const_nhds.sub tb).eventually (gt_mem_nhds (by unfold w1 at w ⊢; linarith))
  have h5 : ∀ᶠ a in 𝓝[<] (1:ℝ), E2 n K (1-a) / E1 n K (1-a) < 1/3 + 1/1000 := by
    have k : (1:ℝ)/((K:ℝ)+1) ≤ 1/3 := by
      have : (2:ℝ) ≤ K := by exact_mod_cast H.hK
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ((ratio_lim H.hKn).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by linarith))
  obtain ⟨a, a1, a2, a3, a4, a5⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
  refine ⟨a, a1, by linarith, a3.le, a4.le, ?_⟩
  have ai : a ∈ Icc (0:ℝ) 1 := ⟨by linarith [a1.1], a1.2.le⟩
  have D0 : 0 < 1 - Q n K a := by
    have := Q_strict H.hK1 H.hKn ai o a1.2
    rw [Q_one H.hK1] at this; linarith
  have e1 := D_eq (n := n) H.hKn a
  have e2 := S_eq (n := n) H.hKn a
  have x : 0 < (1-a)^K := pow_pos (by linarith [a1.2]) K
  have E10 : 0 < E1 n K (1-a) := pos_of_mul_pos_right (e1 ▸ D0) x.le
  rw [div_lt_iff₀ E10] at a5
  rw [e1, e2, mul_assoc, mul_comm (E1 _ _ _)]
  exact mul_le_mul_of_nonneg_left a5.le x.le

/-! ### The six prices -/

noncomputable def mu : Fin 6 → ℝ := ![0, 12/100, 24/100, 36/100, 48/100, 65/100]
noncomputable def wt : Fin 6 → ℝ := ![2/100, 12/100, 12/100, 12/100, 17/100, 45/100]

omit H in
lemma wt_pos (k : Fin 6) : 0 < wt k := by fin_cases k <;> norm_num [wt]
omit H in
lemma wt_sum : ∑ k, wt k = 1 := by simp [Fin.sum_univ_six, wt]; norm_num
omit H in
lemma mu_mem (k : Fin 6) : mu k ∈ Icc (0:ℝ) (65/100) := by fin_cases k <;> norm_num [mu]

omit H in
/-- The level condition: at every level `X` the average over the prices is positive. -/
lemma level {X : ℝ} (hX : X ≤ 1) :
    9/1000 ≤ ∑ k, wt k * (mu k - X + if mu k + 1/3 + 4/1000 < X then 1 else 0) := by
  simp only [Fin.sum_univ_six, wt, mu]
  simp only [Matrix.cons_val]
  have m : ∀ b c : ℝ, b ≤ c → (if c < X then (1:ℝ) else 0) ≤ if b < X then (1:ℝ) else 0 := by
    intro b c h
    split_ifs with h1 h2 <;> linarith
  have nn : ∀ b : ℝ, (0:ℝ) ≤ if b < X then (1:ℝ) else 0 := fun b => by split_ifs <;> norm_num
  have one : ∀ b : ℝ, b < X → (if b < X then (1:ℝ) else 0) = 1 := fun b h => ite_eq_left h
  rcases le_or_gt X (0 + 1/3 + 4/1000) with c0 | c0
  · linarith [nn (0 + 1/3 + 4/1000), nn (12/100 + 1/3 + 4/1000), nn (24/100 + 1/3 + 4/1000),
      nn (36/100 + 1/3 + 4/1000), nn (48/100 + 1/3 + 4/1000), nn (65/100 + 1/3 + 4/1000)]
  rcases le_or_gt X (12/100 + 1/3 + 4/1000) with c1 | c1
  · linarith [one _ c0, nn (12/100 + 1/3 + 4/1000), nn (24/100 + 1/3 + 4/1000),
      nn (36/100 + 1/3 + 4/1000), nn (48/100 + 1/3 + 4/1000), nn (65/100 + 1/3 + 4/1000)]
  rcases le_or_gt X (24/100 + 1/3 + 4/1000) with c2 | c2
  · linarith [one _ c0, one _ c1, nn (24/100 + 1/3 + 4/1000),
      nn (36/100 + 1/3 + 4/1000), nn (48/100 + 1/3 + 4/1000), nn (65/100 + 1/3 + 4/1000)]
  rcases le_or_gt X (36/100 + 1/3 + 4/1000) with c3 | c3
  · linarith [one _ c0, one _ c1, one _ c2,
      nn (36/100 + 1/3 + 4/1000), nn (48/100 + 1/3 + 4/1000), nn (65/100 + 1/3 + 4/1000)]
  rcases le_or_gt X (48/100 + 1/3 + 4/1000) with c4 | c4
  · linarith [one _ c0, one _ c1, one _ c2, one _ c3, nn (48/100 + 1/3 + 4/1000),
      nn (65/100 + 1/3 + 4/1000)]
  rcases le_or_gt X (65/100 + 1/3 + 4/1000) with c5 | c5
  · linarith [one _ c0, one _ c1, one _ c2, one _ c3, one _ c4, nn (65/100 + 1/3 + 4/1000)]
  · linarith [one _ c0, one _ c1, one _ c2, one _ c3, one _ c4, one _ c5]

noncomputable def pr (n K : ℕ) (v : ℝ → ℝ) (a : ℝ) (k : Fin 6) : ℝ :=
  beta n K v a + (2/3 - mu k) * (w1 n K v * (1 - Q n K a))

/-- Basic facts about a cap. -/
lemma cap_facts {a : ℝ} (C : Cap n K v a) :
    a ∈ Icc (0:ℝ) 1 ∧ 0 < 1 - Q n K a ∧ 0 < w1 n K v * (1 - Q n K a) := by
  have ai : a ∈ Icc (0:ℝ) 1 := ⟨by linarith [C.mem.1], C.mem.2.le⟩
  have D0 : 0 < 1 - Q n K a := by
    have := Q_strict H.hK1 H.hKn ai ⟨zero_le_one, le_rfl⟩ C.mem.2
    rw [Q_one H.hK1] at this; linarith
  exact ⟨ai, D0, mul_pos (w1_pos H) D0⟩

/-- Estimates above the cap. -/
lemma above_cap {a t : ℝ} (C : Cap n K v a) (ht : t ∈ Icc a 1) :
    ∃ X e : ℝ, 0 ≤ X ∧ X ≤ 1 ∧ 1 - Q n K t = X * (1 - Q n K a) ∧
      beta n K v t - beta n K v a = e ∧
      w1 n K v * (1 - Q n K a) * (1 - X) - 3/1000 * (w1 n K v * (1 - Q n K a)) ≤ e ∧
      e ≤ w1 n K v * (1 - Q n K a) * (1 - X) + 3/1000 * (w1 n K v * (1 - Q n K a)) ∧
      w1 n K v * (997/1000) ≤ v t - beta n K v t ∧
      v t - beta n K v t ≤ w1 n K v * (1001/1000) := by
  obtain ⟨ai, D0, wD⟩ := cap_facts H C
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ti : t ∈ Icc (0:ℝ) 1 := ⟨ai.1.trans ht.1, ht.2⟩
  have w := w1_pos H
  have qat := Q_mono H ai ti ht.1
  have qt := (Q_mem H ti).2
  have qa : 999/1000 ≤ Q n K a := by linarith [C.small]
  set D := 1 - Q n K a with hD
  set X := (1 - Q n K t) / D with hX
  have X0 : 0 ≤ X := div_nonneg (by linarith) D0.le
  have X1 : X ≤ 1 := (div_le_one D0).2 (by linarith)
  have XD : 1 - Q n K t = X * D := (div_mul_cancel₀ _ D0.ne').symm
  have dq : Q n K t - Q n K a = D * (1 - X) := by
    have : D * (1 - X) = D - X * D := by ring
    rw [this, ← XD, hD]; ring
  have id := beta_diff H ai ti
  set e := beta n K v t - beta n K v a with he
  have lower : (v a - beta n K v a) * (D * (1 - X)) ≤ e * Q n K t := by
    rw [id, ← dq, ← Q_int n K H.hKn, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1
      (((dQ_cont n K).const_mul _).intervalIntegrable _ _) (int_v H ai ti _) fun y hy => ?_
    have yi : y ∈ Icc (0:ℝ) 1 := ⟨ai.1.trans hy.1, hy.2.trans ht.2⟩
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (v_le H ai yi hy.1) _)
      (dQ_nonneg n K yi.1 yi.2)
  have upper : e * Q n K t ≤ (v 1 - beta n K v a) * (D * (1 - X)) := by
    rw [id, ← dq, ← Q_int n K H.hKn, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 (int_v H ai ti _)
      (((dQ_cont n K).const_mul _).intervalIntegrable _ _) fun y hy => ?_
    have yi : y ∈ Icc (0:ℝ) 1 := ⟨ai.1.trans hy.1, hy.2.trans ht.2⟩
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (v_le H yi o yi.2) _)
      (dQ_nonneg n K yi.1 yi.2)
  have Y0 : 0 ≤ D * (1 - X) := mul_nonneg D0.le (by linarith)
  have l2 : w1 n K v * (999/1000) * (D * (1 - X)) ≤ e * Q n K t :=
    (mul_le_mul_of_nonneg_right C.lo Y0).trans lower
  have u2 : e * Q n K t ≤ w1 n K v * (1001/1000) * (D * (1 - X)) :=
    upper.trans (mul_le_mul_of_nonneg_right C.hi Y0)
  have e0 : 0 ≤ e := by
    have : 0 ≤ e * Q n K t := le_trans (mul_nonneg (by positivity) Y0) l2
    exact nonneg_of_mul_nonneg_left this (by linarith)
  have W0 : 0 ≤ w1 n K v * (D * (1 - X)) := mul_nonneg w.le Y0
  have eq1 : e * Q n K t ≤ e := mul_le_of_le_one_right e0 qt
  have eq2 : e * (999/1000) ≤ e * Q n K t := mul_le_mul_of_nonneg_left (qa.trans qat) e0
  have W1 : w1 n K v * (D * (1 - X)) ≤ w1 n K v * D :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right D0.le (by linarith)) w.le
  have eU : e ≤ w1 n K v * (D * (1 - X)) * (1003/1000) := by nlinarith
  have eL : w1 n K v * (D * (1 - X)) * (999/1000) ≤ e := by nlinarith
  have small : w1 n K v * D ≤ w1 n K v * (1/1000) := mul_le_mul_of_nonneg_left C.small w.le
  have wtlo := sub_le_sub_right (v_le H ai ti ht.1) (beta n K v t)
  have wthi : v t - beta n K v t ≤ v 1 - beta n K v a := by
    have := v_le H ti o ht.2
    linarith
  refine ⟨X, e, X0, X1, XD, rfl, by nlinarith, by nlinarith, ?_, wthi.trans C.hi⟩
  have := C.lo
  linarith

/-- **Near the own bid** the capped rounds pay at least as much as the deviation. -/
lemma near {a t d : ℝ} (C : Cap n K v a) (ht : t ∈ Icc a 1)
    (hd : |d - beta n K v t| ≤ w1 n K v * (1 - Q n K a) / 1000) (hdv : d ≤ v t) :
    ∑ k, wt k * ((v t - d) * (if d < pr n K v a k then Q n K a else 1))
      ≤ ∑ k, wt k * ((v t - pr n K v a k) * sh n K a) := by
  obtain ⟨ai, D0, wD⟩ := cap_facts H C
  obtain ⟨X, e, X0, X1, XD, he, el, eu, wl, wu⟩ := above_cap H C ht
  have w := w1_pos H
  have s2 := C.share
  have s1 : sh n K a ≤ 1 := by
    have h := sum_pm n a
    unfold sh
    refine le_trans (Finset.sum_le_sum fun m _ => ?_) h.le
    exact mul_le_of_le_one_right (pm_nonneg n m ai.1 ai.2) (min_le_left _ _)
  set D := 1 - Q n K a with hD
  have qa : Q n K a = 1 - D := by rw [hD]; ring
  set W := w1 n K v * D with hW
  have key : ∀ k, W * (mu k - X + if mu k + 1/3 + 4/1000 < X then 1 else 0) - W * (9/1000)
      ≤ (v t - pr n K v a k) * sh n K a
        - (v t - d) * (if d < pr n K v a k then Q n K a else 1) := by
    intro k
    have mk := mu_mem k
    set θ := 2/3 - mu k with hθ
    have θ0 : 0 ≤ θ := by rw [hθ]; linarith [mk.2]
    have θ1 : θ ≤ 2/3 := by rw [hθ]; linarith [mk.1]
    have hp : pr n K v a k = beta n K v a + θ * W := rfl
    have dl := neg_le_of_abs_le hd
    have du := le_of_abs_le hd
    have dp : d - pr n K v a k = (d - beta n K v t) + e - θ * W := by rw [hp, ← he]; ring
    set A := v t - pr n K v a k with hA
    have Aeq : A = (v t - beta n K v t) + e - θ * W := by rw [hA, hp, ← he]; ring
    have Wsmall : W ≤ w1 n K v * (1/1000) := mul_le_mul_of_nonneg_left C.small w.le
    have e1 : e ≤ W * (1003/1000) := by
      have : W * (1 - X) ≤ W := mul_le_of_le_one_right wD.le (by linarith)
      linarith
    have e0 : -(W * (3/1000)) ≤ e := by
      have : 0 ≤ W * (1 - X) := mul_nonneg wD.le (by linarith)
      linarith
    have tW : θ * W ≤ W * (2/3) := by
      rw [mul_comm W]; exact mul_le_mul_of_nonneg_right θ1 wD.le
    have tW0 : 0 ≤ θ * W := mul_nonneg θ0 wD.le
    have Al : w1 n K v * (996/1000) ≤ A := by rw [Aeq]; linarith
    have Au : A ≤ w1 n K v * (1003/1000) := by rw [Aeq]; linarith
    have A0 : 0 ≤ A := le_trans (by positivity) Al
    have sQ : D * (1/3 - 1/1000 + 1/3) ≤ sh n K a - Q n K a := by rw [qa]; linarith
    split_ifs with c2 c1 c1
    · -- the deviator is below the price and the level is high
      have h1 : (v t - d) = A - (d - pr n K v a k) := by rw [hA]; ring
      have h2 : A * (sh n K a - Q n K a) + (d - pr n K v a k) * Q n K a
          = A * sh n K a - (v t - d) * Q n K a := by rw [h1]; ring
      have h3 : w1 n K v * (996/1000) * (D * (1/3 - 1/1000 + 1/3))
          ≤ A * (sh n K a - Q n K a) :=
        mul_le_mul Al sQ (mul_nonneg D0.le (by norm_num)) A0
      have h4 : d - pr n K v a k ≤ (d - pr n K v a k) * Q n K a := by
        have n0 : d - pr n K v a k ≤ 0 := by linarith
        have := mul_le_mul_of_nonpos_left (Q_mem H ai).2 n0
        linarith
      rw [← h2]
      have : W * (mu k - X + 1) - W * (9/1000)
          ≤ W * (996/1000 * (1/3 - 1/1000 + 1/3)) + (d - pr n K v a k) := by
        rw [dp]
        have : θ * W = W * (2/3) - W * mu k := by rw [hθ]; ring
        linarith
      have h5 : w1 n K v * (996/1000) * (D * (1/3 - 1/1000 + 1/3))
          = W * (996/1000 * (1/3 - 1/1000 + 1/3)) := by rw [hW]; ring
      linarith
    · -- a high level forces the deviator below the price
      exfalso
      apply c1
      have h : W * (mu k + 1/3 + 4/1000) < W * X := mul_lt_mul_of_pos_left c2 wD
      have : θ * W = W * (2/3) - W * mu k := by rw [hθ]; ring
      have : d - pr n K v a k < 0 := by rw [dp]; linarith
      linarith
    · have h1 : (v t - d) = A - (d - pr n K v a k) := by rw [hA]; ring
      have h2 : A * (sh n K a - Q n K a) + (d - pr n K v a k) * Q n K a
          = A * sh n K a - (v t - d) * Q n K a := by rw [h1]; ring
      have h3 : w1 n K v * (996/1000) * (D * (1/3 - 1/1000 + 1/3))
          ≤ A * (sh n K a - Q n K a) :=
        mul_le_mul Al sQ (mul_nonneg D0.le (by norm_num)) A0
      have h4 : d - pr n K v a k ≤ (d - pr n K v a k) * Q n K a := by
        have n0 : d - pr n K v a k ≤ 0 := by linarith
        have := mul_le_mul_of_nonpos_left (Q_mem H ai).2 n0
        linarith
      rw [← h2]
      have : W * (mu k - X + 0) - W * (9/1000)
          ≤ W * (996/1000 * (1/3 - 1/1000 + 1/3)) + (d - pr n K v a k) := by
        rw [dp]
        have : θ * W = W * (2/3) - W * mu k := by rw [hθ]; ring
        linarith
      have h5 : w1 n K v * (996/1000) * (D * (1/3 - 1/1000 + 1/3))
          = W * (996/1000 * (1/3 - 1/1000 + 1/3)) := by rw [hW]; ring
      linarith
    · have h1 : (v t - d) * 1 = A - (d - pr n K v a k) := by rw [hA]; ring
      have h2 : (d - pr n K v a k) - (1 - sh n K a) * A = A * sh n K a - (v t - d) * 1 := by
        rw [h1]; ring
      have h3 : (1 - sh n K a) * A ≤ D * (1/3 + 1/1000) * (w1 n K v * (1003/1000)) :=
        mul_le_mul s2 Au A0 (mul_nonneg D0.le (by norm_num))
      have h4 : D * (1/3 + 1/1000) * (w1 n K v * (1003/1000))
          = W * ((1/3 + 1/1000) * (1003/1000)) := by rw [hW]; ring
      rw [← h2, dp]
      have : θ * W = W * (2/3) - W * mu k := by rw [hθ]; ring
      linarith
  have lv := level (X := X) X1
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    mul_le_mul_of_nonneg_left (key k) (wt_pos k).le
  have l : ∑ k, wt k * (W * (mu k - X + if mu k + 1/3 + 4/1000 < X then 1 else 0) - W * (9/1000))
      = W * (∑ k, wt k * (mu k - X + if mu k + 1/3 + 4/1000 < X then 1 else 0)) - W * (9/1000) := by
    have : W * (9/1000) = ∑ k, wt k * (W * (9/1000)) := by
      rw [← Finset.sum_mul, wt_sum, one_mul]
    rw [Finset.mul_sum]
    conv_rhs => rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have r : ∑ k, wt k * ((v t - pr n K v a k) * sh n K a
        - (v t - d) * (if d < pr n K v a k then Q n K a else 1))
      = ∑ k, wt k * ((v t - pr n K v a k) * sh n K a)
        - ∑ k, wt k * ((v t - d) * (if d < pr n K v a k then Q n K a else 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [l, r] at h
  have := mul_le_mul_of_nonneg_left lv wD.le
  linarith


end Analysis

/-! ### The model -/

/-- Law of a type: uniform on (0,1). -/
noncomputable def τ : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure τ := ⟨by simp [τ]⟩
instance : NullSingletonClass τ := by unfold τ; infer_instance

lemma τ_ae_mem : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo

variable {N K : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

/-- A play with `N` bidders and `K` items.  Outcome `ω = (signal, x)`, `x i = (type, own
randomness)`.  `B i (signal, type, own randomness)` is the bid, `q i ω` the probability that `i`
wins an item.  A bidder with fewer than `K` rivals bidding at least as much wins; a bidder with
`K` or more strictly higher bids loses. -/
structure Play (N K : ℕ) (S R : Type*) [MeasurableSpace S] [MeasurableSpace R] where
  B : Fin N → S × (ℝ × R) → ℝ
  hBm : ∀ i, Measurable (B i)
  hB0 : ∀ i y, 0 ≤ B i y
  q : Fin N → S × (Fin N → ℝ × R) → ℝ
  hqm : ∀ i, Measurable (q i)
  hq0 : ∀ i ω, 0 ≤ q i ω
  hq1 : ∀ i ω, q i ω ≤ 1
  hqK : ∀ ω, ∑ i, q i ω ≤ K
  hwin : ∀ i ω, (Finset.univ.filter fun j => j ≠ i ∧ B i (ω.1, ω.2 i) ≤ B j (ω.1, ω.2 j)).card < K
    → q i ω = 1
  hlose : ∀ i ω, K ≤ (Finset.univ.filter fun j => B i (ω.1, ω.2 i) < B j (ω.1, ω.2 j)).card
    → q i ω = 0

/-! ### Even ties -/

/-- Number of bids strictly above bid `i`. -/
noncomputable def above (b : Fin N → ℝ) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j => b i < b j).card
/-- Number of bids equal to bid `i` (itself included). -/
noncomputable def tied (b : Fin N → ℝ) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j => b j = b i).card

/-- Even ties: `m` bidders tied for `r` remaining items each win with probability `min 1 (r/m)`. -/
noncomputable def share (K : ℕ) (b : Fin N → ℝ) (i : Fin N) : ℝ :=
  min 1 (((K - above b i : ℕ) : ℝ) / tied b i)

lemma tied_pos (b : Fin N → ℝ) (i : Fin N) : 0 < tied b i :=
  Finset.card_pos.2 ⟨i, by simp⟩

lemma share_eq (b : Fin N → ℝ) (i : Fin N) :
    share K b i = ∑ p ∈ Finset.range K,
      if above b i ≤ p ∧ p < above b i + tied b i then ((tied b i : ℝ))⁻¹ else 0 := by
  have hm := tied_pos b i
  have hm' : (0:ℝ) < tied b i := by exact_mod_cast hm
  have hc : ((Finset.range K).filter fun p => above b i ≤ p ∧ p < above b i + tied b i)
      = Finset.Ico (above b i) (min K (above b i + tied b i)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff]; tauto
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hc, Nat.card_Ico,
    nsmul_eq_mul]
  have e : min K (above b i + tied b i) - above b i = min (tied b i) (K - above b i) := by omega
  rw [e, share, ← div_eq_mul_inv, Nat.cast_min, ← min_div_div_right hm'.le, div_self hm'.ne']

lemma sum_share_le (b : Fin N → ℝ) : ∑ i, share K b i ≤ K := by
  simp only [share_eq]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun p _ => ?_) (by simp)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  set F := Finset.univ.filter fun i => above b i ≤ p ∧ p < above b i + tied b i with hF
  rcases F.eq_empty_or_nonempty with h | ⟨i0, hi0⟩
  · rw [h]; simp
  have key : ∀ i j, b i < b j → above b j + tied b j ≤ above b i := by
    intro i j hij
    have hd : Disjoint (Finset.univ.filter fun l => b j < b l)
        (Finset.univ.filter fun l => b l = b j) := by
      rw [Finset.disjoint_filter]; intro l _ h e; rw [e] at h; exact lt_irrefl _ h
    unfold above tied
    rw [← Finset.card_union_of_disjoint hd]
    refine Finset.card_le_card fun l hl => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rcases hl with h | h
    · exact hij.trans h
    · rw [h]; exact hij
  have same : ∀ i ∈ F, b i = b i0 := by
    intro i hi
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi0
    rcases lt_trichotomy (b i) (b i0) with h | h | h
    · have := key _ _ h; omega
    · exact h
    · have := key _ _ h; omega
  have ht : ∀ i ∈ F, ((tied b i : ℝ))⁻¹ = ((tied b i0 : ℝ))⁻¹ := by
    intro i hi; unfold tied; rw [same i hi]
  rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
    div_le_one (by exact_mod_cast tied_pos b i0)]
  refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact same i hi

/-- Any measurable non-negative bids, ties split evenly. -/
noncomputable def mkPlay (K : ℕ) (B : Fin N → S × (ℝ × R) → ℝ) (hBm : ∀ i, Measurable (B i))
    (hB0 : ∀ i y, 0 ≤ B i y) : Play N K S R where
  B := B
  hBm := hBm
  hB0 := hB0
  q i ω := share K (fun j => B j (ω.1, ω.2 j)) i
  hqm i := by
    have hb : ∀ j, Measurable (fun ω : S × (Fin N → ℝ × R) => B j (ω.1, ω.2 j)) := fun j =>
      (hBm j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    have h1 : Measurable (fun ω : S × (Fin N → ℝ × R) =>
        above (fun j => B j (ω.1, ω.2 j)) i) := by
      unfold above
      simp only [Finset.card_filter]
      exact Finset.measurable_fun_sum _ fun j _ =>
        Measurable.ite (measurableSet_lt (hb i) (hb j)) measurable_const measurable_const
    have h2 : Measurable (fun ω : S × (Fin N → ℝ × R) =>
        tied (fun j => B j (ω.1, ω.2 j)) i) := by
      unfold tied
      simp only [Finset.card_filter]
      exact Finset.measurable_fun_sum _ fun j _ =>
        Measurable.ite (measurableSet_eq_fun (hb j) (hb i)) measurable_const measurable_const
    unfold share
    refine measurable_const.min (Measurable.div ?_ ?_)
    · exact (measurable_from_nat (f := fun a : ℕ => ((K - a : ℕ) : ℝ))).comp h1
    · exact (measurable_from_nat (f := fun a : ℕ => (a : ℝ))).comp h2
  hq0 i ω := le_min zero_le_one (by positivity)
  hq1 i ω := min_le_left _ _
  hqK ω := sum_share_le _
  hwin i ω h := by
    set b := fun j => B j (ω.1, ω.2 j) with hb
    have h' : above b i + tied b i ≤ K := by
      have e : (Finset.univ.filter fun j => j ≠ i ∧ b i ≤ b j)
          = ((Finset.univ.filter fun j => b i < b j) ∪
              (Finset.univ.filter fun j => b j = b i)).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_union]
        rw [le_iff_lt_or_eq, eq_comm (a := b i)]
      have hd : Disjoint (Finset.univ.filter fun j => b i < b j)
          (Finset.univ.filter fun j => b j = b i) := by
        rw [Finset.disjoint_filter]; intro l _ h e; rw [e] at h; exact lt_irrefl _ h
      change (Finset.univ.filter fun j => j ≠ i ∧ b i ≤ b j).card < K at h
      rw [e, Finset.card_erase_of_mem (by simp), Finset.card_union_of_disjoint hd] at h
      unfold above tied; omega
    have hm' : (0:ℝ) < tied b i := by exact_mod_cast tied_pos b i
    refine min_eq_left ?_
    rw [le_div_iff₀ hm', one_mul]
    exact_mod_cast (show tied b i ≤ K - above b i by omega)
  hlose i ω h := by
    set b := fun j => B j (ω.1, ω.2 j) with hb
    have : K - above b i = 0 := Nat.sub_eq_zero_of_le h
    simp [share, this]

/-! ### Payoffs and no regret -/

variable (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- Law of (type, own randomness) of one bidder. -/
noncomputable def ν : Measure (ℝ × R) := τ.prod ρ
instance : IsProbabilityMeasure (ν ρ) := by unfold ν; infer_instance
noncomputable def π (N : ℕ) : Measure (Fin N → ℝ × R) := Measure.pi fun _ => ν ρ
instance : IsProbabilityMeasure (π ρ N) := by unfold π; infer_instance
noncomputable def μ (N : ℕ) : Measure (S × (Fin N → ℝ × R)) := σ.prod (π ρ N)
instance : IsProbabilityMeasure (μ σ ρ N) := by unfold μ; infer_instance

/-- Bidder `i` gets type `t`, keeping the own randomness. -/
def upd (i : Fin N) (t : ℝ) (ω : S × (Fin N → ℝ × R)) : S × (Fin N → ℝ × R) :=
  (ω.1, Function.update ω.2 i (t, (ω.2 i).2))

namespace Play
variable (G : Play N K S R)

/-- The bid of `i` at outcome `ω`. -/
def b (i : Fin N) (ω : S × (Fin N → ℝ × R)) : ℝ := G.B i (ω.1, ω.2 i)
lemma bm (i) : Measurable (G.b i) :=
  (G.hBm i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Probability that `i` wins, given type `t`. -/
noncomputable def W (i : Fin N) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω)) ∂(μ σ ρ N)
/-- Expected payment of `i` (the own bid when winning), given type `t`. -/
noncomputable def Pay (i : Fin N) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω) * G.b i (upd i t ω)) ∂(μ σ ρ N)

/-- `G'` is `G` except that bidder `i` always bids `d`; its tie rule is its own. -/
def Deviates (G' G : Play N K S R) (i : Fin N) (d : ℝ) : Prop :=
  (∀ y, G'.B i y = d) ∧ ∀ j, j ≠ i → G'.B j = G.B j

/-- **No regret** with value function `v`: for every bidder and every fixed bid `d ≥ 0`, for a.e.
type `t`, `v t·W' - d·W' ≤ v t·W - Pay`: bidding `d` in every round (under any tie rule) pays at
most as much as following.  Written without subtraction. -/
def NoRegret (G : Play N K S R) (σ : Measure S) (ρ : Measure R) (v : ℝ → ℝ) : Prop :=
  ∀ (i : Fin N) (d : ℝ), 0 ≤ d → ∀ G' : Play N K S R, G'.Deviates G i d → ∀ᵐ t ∂τ,
    ENNReal.ofReal (v t) * G'.W σ ρ i t + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + ENNReal.ofReal d * G'.W σ ρ i t

end Play

/-- There is a deviating play for every bidder and bid, so `NoRegret` is not vacuous. -/
lemma exists_deviation (G : Play N K S R) (i : Fin N) {d : ℝ} (hd : 0 ≤ d) :
    ∃ G' : Play N K S R, G'.Deviates G i d := by
  refine ⟨mkPlay K (Function.update G.B i (fun _ => d)) (fun j => ?_) (fun j y => ?_), ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp only [Function.update_self]; exact measurable_const
    · rw [Function.update_of_ne h]; exact G.hBm j
  · by_cases h : j = i
    · subst h; simpa only [Function.update_self] using hd
    · rw [Function.update_of_ne h]; exact G.hB0 j y
  · intro y; simp [mkPlay]
  · intro j hj; simp [mkPlay, Function.update_of_ne hj]

/-! ### Probabilities -/

lemma upd_meas (i : Fin N) :
    Measurable (fun w : ℝ × (S × (Fin N → ℝ × R)) => upd i w.1 w.2) := by
  refine (measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval (fun j => ?_))
  have hx : ∀ j, Measurable (fun w : ℝ × (S × (Fin N → ℝ × R)) => w.2.2 j) :=
    fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]
    exact measurable_fst.prodMk (measurable_snd.comp (hx j))
  · simp only [Function.update_of_ne h]; exact hx j

lemma upd_meas1 (i : Fin N) (t : ℝ) : Measurable (upd (S := S) (R := R) i t) :=
  (upd_meas i).comp (measurable_prodMk_left (x := t))

lemma ν_fst {A : Set ℝ} (hA : MeasurableSet A) : ν ρ {y | y.1 ∈ A} = τ A := by
  have : {y : ℝ × R | y.1 ∈ A} = A ×ˢ univ := by ext; simp
  rw [this, ν, Measure.prod_prod, measure_univ, mul_one]

lemma π_ae_type (j : Fin N) {P : ℝ → Prop} (h : ∀ᵐ t ∂τ, P t) : ∀ᵐ x ∂(π ρ N), P (x j).1 := by
  have h1 : ∀ᵐ y ∂(ν ρ), P y.1 :=
    (show MeasurePreserving Prod.fst (ν ρ) τ by
      unfold ν; exact measurePreserving_fst).quasiMeasurePreserving.ae h
  exact (measurePreserving_eval (fun _ : Fin N => ν ρ) j).quasiMeasurePreserving.ae h1

lemma τ_real_Ioi {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : τ.real (Ioi t) = 1 - t := by
  rw [measureReal_def, τ, Measure.restrict_apply measurableSet_Ioi, inter_comm, Ioo_inter_Ioi,
    max_eq_right h0, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]

lemma τ_real_Iic {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : τ.real (Iic t) = t := by
  have h := probReal_compl_eq_one_sub (μ := τ) (measurableSet_Ioi (a := t))
  rw [compl_Ioi, τ_real_Ioi h0 h1] at h
  rw [h]; ring

/-- Number of rivals of `i` with a type above `y`. -/
noncomputable def cnt (i : Fin N) (y : ℝ) (x : Fin N → ℝ × R) : ℕ :=
  ((Finset.univ.erase i).filter fun j => y < (x j).1).card

/-- The rivals above `y` are exactly those in `T`. -/
def cell (i : Fin N) (y : ℝ) (T : Finset (Fin N)) : Set (Fin N → ℝ × R) :=
  univ.pi fun j => {z | j ≠ i → if j ∈ T then z.1 ∈ Ioi y else z.1 ∈ Iic y}

lemma cell_meas (i : Fin N) (y : ℝ) (T : Finset (Fin N)) :
    MeasurableSet (cell (R := R) i y T) := by
  refine MeasurableSet.univ_pi fun j => ?_
  by_cases h : j = i
  · have : {z : ℝ × R | j ≠ i → if j ∈ T then z.1 ∈ Ioi y else z.1 ∈ Iic y} = univ := by
      ext z; simp [h]
    rw [this]; exact MeasurableSet.univ
  by_cases hT : j ∈ T
  · have : {z : ℝ × R | j ≠ i → if j ∈ T then z.1 ∈ Ioi y else z.1 ∈ Iic y}
        = Prod.fst ⁻¹' Ioi y := by ext z; simp [h, hT]
    rw [this]; exact measurableSet_Ioi.preimage measurable_fst
  · have : {z : ℝ × R | j ≠ i → if j ∈ T then z.1 ∈ Ioi y else z.1 ∈ Iic y}
        = Prod.fst ⁻¹' Iic y := by ext z; simp [h, hT]
    rw [this]; exact measurableSet_Iic.preimage measurable_fst

lemma mem_cell {i : Fin N} {y : ℝ} {T : Finset (Fin N)} (hT : T ⊆ Finset.univ.erase i)
    (x : Fin N → ℝ × R) :
    x ∈ cell i y T ↔ (Finset.univ.erase i).filter (fun j => y < (x j).1) = T := by
  simp only [cell, mem_univ_pi, mem_ofPred_eq]
  constructor
  · intro h
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hj, hy⟩
      by_contra c
      have := h j hj
      rw [ite_eq_right c] at this
      exact absurd hy (not_lt.2 this)
    · intro hj
      have ne := (Finset.mem_erase.1 (hT hj)).1
      have := h j ne
      rw [ite_eq_left hj] at this
      exact ⟨ne, this⟩
  · intro h j hj
    split
    · rename_i c
      rw [← h] at c
      exact (Finset.mem_filter.1 c).2
    · rename_i c
      change (x j).1 ≤ y
      refine not_lt.1 fun hy => c ?_
      rw [← h]
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, hy⟩

lemma cell_measure (i : Fin N) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {T : Finset (Fin N)}
    (hT : T ⊆ Finset.univ.erase i) :
    (π ρ N).real (cell i y T) = (1 - y)^T.card * y^(N - 1 - T.card) := by
  have e : ∀ j ∈ Finset.univ.erase i,
      (ν ρ).real {z : ℝ × R | j ≠ i → if j ∈ T then z.1 ∈ Ioi y else z.1 ∈ Iic y}
        = if j ∈ T then 1 - y else y := by
    intro j hj
    have ne := (Finset.mem_erase.1 hj).1
    by_cases c : j ∈ T
    · rw [show {z : ℝ × R | j ≠ i → if j ∈ T then z.1 ∈ Ioi y else z.1 ∈ Iic y}
          = {z | z.1 ∈ Ioi y} by ext z; simp [ne, c], ite_eq_left c, measureReal_def,
        ν_fst ρ measurableSet_Ioi, ← measureReal_def, τ_real_Ioi h0 h1]
    · rw [show {z : ℝ × R | j ≠ i → if j ∈ T then z.1 ∈ Ioi y else z.1 ∈ Iic y}
          = {z | z.1 ∈ Iic y} by ext z; simp [ne, c], ite_eq_right c, measureReal_def,
        ν_fst ρ measurableSet_Iic, ← measureReal_def, τ_real_Iic h0 h1]
  have ei : {z : ℝ × R | i ≠ i → if i ∈ T then z.1 ∈ Ioi y else z.1 ∈ Iic y} = univ := by
    ext z; simp
  rw [measureReal_def, cell, π, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ei, measure_univ,
    ENNReal.toReal_one, one_mul]
  simp only [← measureReal_def]
  rw [Finset.prod_congr rfl e, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT, Finset.filter_notMem_eq_sdiff,
    Finset.card_sdiff_of_subset hT, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

/-- A function of the number of rivals above `y` has binomial expectation. -/
lemma int_cnt (i : Fin N) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (f : ℕ → ℝ) :
    Integrable (fun x : Fin N → ℝ × R => f (cnt i y x)) (π ρ N) ∧
    ∫ x, f (cnt i y x) ∂(π ρ N) = ∑ m ∈ Finset.range (N - 1 + 1), pm (N-1) m y * f m := by
  have card : (Finset.univ.erase i : Finset (Fin N)).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  set P := (Finset.univ.erase i : Finset (Fin N)).powerset with hP
  have e : (fun x : Fin N → ℝ × R => f (cnt i y x))
      = fun x => ∑ T ∈ P, (cell i y T).indicator (fun _ => f T.card) x := by
    funext x
    set T0 := (Finset.univ.erase i).filter (fun j => y < (x j).1) with hT0
    have m0 : T0 ∈ P := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single_of_mem T0 m0 fun T hT ne => ?_]
    · rw [indicator_of_mem ((mem_cell (Finset.mem_powerset.1 m0) x).2 hT0.symm)]
      rfl
    · refine indicator_of_notMem (fun h => ne ?_) _
      exact ((mem_cell (Finset.mem_powerset.1 hT) x).1 h).symm
  have hi : ∀ T ∈ P, Integrable ((cell (R := R) i y T).indicator (fun _ => f T.card)) (π ρ N) :=
    fun T _ => (integrable_const _).indicator (cell_meas i y T)
  rw [e]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  have v : ∀ T ∈ P, ∫ x, (cell (R := R) i y T).indicator (fun _ => f T.card) x ∂(π ρ N)
      = (1 - y)^T.card * y^(N - 1 - T.card) * f T.card := by
    intro T hT
    rw [integral_indicator_const _ (cell_meas i y T),
      cell_measure ρ i h0 h1 (Finset.mem_powerset.1 hT), smul_eq_mul]
  rw [Finset.sum_congr rfl v, hP, Finset.sum_powerset, card]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (1 - y)^m * y^(N - 1 - m) * f m) fun T hT => by
    rw [(Finset.mem_powersetCard.1 hT).2], Finset.sum_const, Finset.card_powersetCard, card,
    nsmul_eq_mul]
  unfold pm; ring

lemma int_lt (i : Fin N) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (hK : K ≤ N - 1) :
    ∫ x : Fin N → ℝ × R, (if cnt i y x < K then (1:ℝ) else 0) ∂(π ρ N) = Q (N-1) K y := by
  rw [(int_cnt ρ i h0 h1 (fun m => if m < K then (1:ℝ) else 0)).2, Q]
  rw [← Finset.sum_range_add_sum_Ico _ (show K ≤ N - 1 + 1 by omega)]
  have z : ∑ m ∈ Finset.Ico K (N-1+1), pm (N-1) m y * (if m < K then (1:ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hm).1), mul_zero]
  rw [z, add_zero]
  exact Finset.sum_congr rfl fun m hm => by
    rw [ite_eq_left (Finset.mem_range.1 hm), mul_one]

/-! ### Winning probabilities -/

lemma rivals_filter (i : Fin N) (P Q' : Fin N → Prop) [DecidablePred P] [DecidablePred Q']
    (hi : ¬ P i) (h : ∀ j, j ≠ i → (P j ↔ Q' j)) :
    Finset.univ.filter P = (Finset.univ.erase i).filter Q' := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  by_cases c : j = i
  · subst c; simp [hi]
  · simp [c, h j c]

/-- If the rivals bidding above (equivalently: at least) the own bid are those with types above
`y`, then `i` wins exactly when there are fewer than `K` of them. -/
lemma q_cnt (G : Play N K S R) (i : Fin N) (ω : S × (Fin N → ℝ × R)) (y : ℝ)
    (h : ∀ j, j ≠ i → (y < (ω.2 j).1 → G.b i ω < G.b j ω) ∧ ((ω.2 j).1 ≤ y → G.b j ω < G.b i ω)) :
    G.q i ω = if cnt i y ω.2 < K then 1 else 0 := by
  split
  · rename_i c
    refine G.hwin i ω (lt_of_le_of_lt (le_of_eq (congrArg Finset.card ?_)) c)
    refine rivals_filter i _ _ (fun h => h.1 rfl) fun j hj => ?_
    constructor
    · intro hb
      refine not_le.1 fun le => ?_
      exact absurd hb.2 (not_le.2 ((h j hj).2 le))
    · intro lt
      exact ⟨hj, le_of_lt ((h j hj).1 lt)⟩
  · rename_i c
    refine G.hlose i ω ((not_lt.1 c).trans (le_of_eq (congrArg Finset.card ?_).symm))
    refine rivals_filter i _ _ (lt_irrefl _) fun j hj => ?_
    constructor
    · intro hb
      refine not_le.1 fun le => ?_
      exact absurd hb (not_lt.2 ((h j hj).2 le).le)
    · exact (h j hj).1

/-- A deviator loses when at least `K` rivals bid above `d`. -/
lemma dev_q {G' : Play N K S R} {i : Fin N} {d y : ℝ} (hB : ∀ z, G'.B i z = d)
    (ω : S × (Fin N → ℝ × R)) (h : ∀ j, j ≠ i → y < (ω.2 j).1 → d < G'.b j ω) :
    G'.q i ω ≤ if cnt i y ω.2 < K then 1 else 0 := by
  split
  · exact G'.hq1 _ _
  · rename_i c
    refine le_of_eq (G'.hlose i ω ((not_lt.1 c).trans (Finset.card_le_card fun j hj => ?_)))
    obtain ⟨hj, hy⟩ := Finset.mem_filter.1 hj
    have ne := (Finset.mem_erase.1 hj).1
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hB]
    exact h j ne hy

/-! ### The play -/

variable (n K) in
noncomputable def clamp (t : ℝ) : ℝ := max 0 (min t 1)
lemma clamp_mem (t : ℝ) : clamp t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
lemma clamp_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : clamp t = t := by
  unfold clamp; rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
lemma clamp_cont : Continuous clamp :=
  continuous_const.max (continuous_id.min continuous_const)

section Main
variable {n K : ℕ} {v : ℝ → ℝ} (H : Law n K v) {a : ℝ} (C : Cap n K v a)

include H in
lemma beta_clamp_cont : Continuous (fun t => beta n K v (clamp t)) :=
  (beta_cont H).comp_continuous clamp_cont clamp_mem

include H C in
lemma pr_facts (k : Fin 6) :
    beta n K v a < pr n K v a k ∧ pr n K v a k < v a ∧ pr n K v a k < beta n K v 1 := by
  obtain ⟨ai, D0, wD⟩ := cap_facts H C
  have w := w1_pos H
  have mk := mu_mem k
  have th : 0 < 2/3 - mu k := by linarith [mk.2]
  have th' : 2/3 - mu k ≤ 2/3 := by linarith [mk.1]
  have up : (2/3 - mu k) * (w1 n K v * (1 - Q n K a)) ≤ w1 n K v * (2/3 * (1/1000)) := by
    have h1 : w1 n K v * (1 - Q n K a) ≤ w1 n K v * (1/1000) :=
      mul_le_mul_of_nonneg_left C.small w.le
    have h2 := mul_le_mul th' h1 wD.le (by norm_num)
    linarith
  have h1 : beta n K v a < pr n K v a k := lt_add_of_pos_right _ (mul_pos th wD)
  refine ⟨h1, ?_, ?_⟩
  · have := C.lo; unfold pr; nlinarith
  · obtain ⟨X, e, X0, X1, XD, he, el, eu, -, -⟩ := above_cap H C (t := 1) ⟨C.mem.2.le, le_rfl⟩
    have Xz : X = 0 := by
      rw [Q_one H.hK1, sub_self] at XD
      rcases mul_eq_zero.1 XD.symm with h | h
      · exact h
      · exact absurd h D0.ne'
    subst Xz
    have q := mul_le_mul_of_nonneg_right th' wD.le
    unfold pr
    linarith

/-- The signal: `0` the usual round, `k+1` the round with price `pr k`. -/
noncomputable def wgt (ε : ℝ) : Fin 7 → ℝ := Fin.cons (1 - ε) fun k => ε * wt k
noncomputable def sig (ε : ℝ) : Measure (Fin 7) := ∑ s, ENNReal.ofReal (wgt ε s) • Measure.dirac s

variable (n K v a) in
/-- Bid of a type `t` in round `s`. -/
noncomputable def bid (s : Fin 7) (t : ℝ) : ℝ :=
  Fin.cases (beta n K v t) (fun k => if t ≤ a then beta n K v t else pr n K v a k) s

variable {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1)

include hε in
lemma wgt_nonneg (s : Fin 7) : 0 ≤ wgt ε s := by
  refine Fin.cases ?_ (fun k => ?_) s
  · simpa [wgt] using sub_nonneg.2 hε.2
  · simpa [wgt] using mul_nonneg hε.1 (wt_pos k).le

lemma sum_wgt (f : Fin 7 → ℝ) :
    ∑ s, wgt ε s * f s = (1 - ε) * f 0 + ε * ∑ k, wt k * f k.succ := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by simp [wgt]) (Finset.sum_congr rfl fun k _ => ?_)
  simp [wgt]; ring

include hε in
lemma sig_prob : IsProbabilityMeasure (sig ε) := by
  refine ⟨?_⟩
  unfold sig
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => wgt_nonneg hε s]
  have := sum_wgt (ε := ε) (fun _ => 1)
  simp only [mul_one, wt_sum] at this
  rw [this, sub_add_cancel, ENNReal.ofReal_one]

include hε in
lemma int_sig (f : Fin 7 → ℝ) : ∫ s, f s ∂(sig ε) = ∑ s, wgt ε s * f s := by
  unfold sig
  haveI : IsProbabilityMeasure (sig ε) := sig_prob hε
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (wgt_nonneg hε s),
      smul_eq_mul]
  · intro s _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

include H C in
lemma bid_nonneg (s : Fin 7) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ bid n K v a s t := by
  obtain ⟨ai, D0, wD⟩ := cap_facts H C
  refine Fin.cases ?_ (fun k => ?_) s
  · exact beta_nonneg H ht
  · change 0 ≤ if t ≤ a then beta n K v t else pr n K v a k
    split
    · exact beta_nonneg H ht
    · exact (beta_nonneg H ai).trans (pr_facts H C k).1.le

variable (n K v a) in
noncomputable def capB {N : ℕ} (_ : Fin N) (y : Fin 7 × (ℝ × ℝ)) : ℝ :=
  bid n K v a y.1 (clamp y.2.1)
variable (n K v) in
noncomputable def usB {N : ℕ} (_ : Fin N) (y : Fin 7 × (ℝ × ℝ)) : ℝ := beta n K v (clamp y.2.1)

include H in
lemma capBm {N : ℕ} (j : Fin N) : Measurable (capB n K v a j) := by
  have h : ∀ s : Fin 7, Measurable (fun t : ℝ => bid n K v a s (clamp t)) := by
    intro s
    refine Fin.cases ?_ (fun k => ?_) s
    · exact (beta_clamp_cont H).measurable
    · exact Measurable.ite (measurableSet_le clamp_cont.measurable measurable_const)
        (beta_clamp_cont H).measurable measurable_const
  have h2 : Measurable (fun p : Fin 7 × ℝ => bid n K v a p.1 (clamp p.2)) :=
    measurable_from_prod_countable_right h
  exact h2.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

include H in
lemma usBm {N : ℕ} (j : Fin N) : Measurable (usB n K v j) :=
  (beta_clamp_cont H).measurable.comp (measurable_fst.comp measurable_snd)

/-- The play: ties split evenly. -/
noncomputable def capPlay (N : ℕ) : Play N K (Fin 7) ℝ :=
  mkPlay K (capB n K v a) (capBm H) (fun _ _ => bid_nonneg H C _ (clamp_mem _))
/-- The usual equilibrium, ties split evenly. -/
noncomputable def usPlay (N : ℕ) : Play N K (Fin 7) ℝ :=
  mkPlay K (usB n K v) (usBm H) (fun _ _ => beta_nonneg H (clamp_mem _))

lemma cap_b {N : ℕ} (i j : Fin N) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (s : Fin 7)
    (x : Fin N → ℝ × ℝ) (hj : (x j).1 ∈ Ioo (0:ℝ) 1) :
    (capPlay H C N).b j (upd i t (s, x)) = bid n K v a s (if j = i then t else (x j).1) := by
  by_cases h : j = i
  · subst h
    simp [capPlay, mkPlay, Play.b, capB, upd, clamp_eq ht]
  · simp [capPlay, mkPlay, Play.b, capB, upd, Function.update_of_ne h, clamp_eq hj, h]

/-- Win probability when following. -/
noncomputable def wn (n K : ℕ) (a : ℝ) (s : Fin 7) (t : ℝ) : ℝ :=
  Fin.cases (Q n K t) (fun _ => if t ≤ a then Q n K t else sh n K a) s

include H C in
lemma cap_inner {N : ℕ} (hn : n = N - 1) (i : Fin N) (s : Fin 7) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hta : t ≠ a) :
    ∫ x, (capPlay H C N).q i (upd i t (s, x)) ∂(π τ N) = wn n K a s t := by
  obtain ⟨ai, D0, wD⟩ := cap_facts H C
  have ti := Ioo_subset_Icc_self ht
  have m : ∀ᵐ x ∂(π τ N), ∀ j : Fin N, (x j).1 ∈ Ioo (0:ℝ) 1 ∧ (x j).1 ≠ t :=
    ae_all_iff.2 fun j => π_ae_type τ j (τ_ae_mem.and (Measure.ae_ne _ _))
  have K' : K ≤ N - 1 := hn ▸ H.hKn
  -- the case where everybody relevant bids as usual
  have usual : (bid n K v a s t = beta n K v t) →
      (∀ u ∈ Ioo (0:ℝ) 1, t < u → beta n K v t < bid n K v a s u) →
      (∀ u ∈ Ioo (0:ℝ) 1, u < t → bid n K v a s u = beta n K v u) →
      ∫ x, (capPlay H C N).q i (upd i t (s, x)) ∂(π τ N) = Q n K t := by
    intro own hi lo
    have e : ∫ x, (capPlay H C N).q i (upd i t (s, x)) ∂(π τ N)
        = ∫ x : Fin N → ℝ × ℝ, (if cnt i t x < K then (1:ℝ) else 0) ∂(π τ N) := by
      refine integral_congr_ae ?_
      filter_upwards [m] with x hx
      have c : cnt i t (upd i t (s, x)).2 = cnt i t x := by
        unfold cnt
        refine congrArg _ (Finset.filter_congr fun j hj => ?_)
        simp [upd, Function.update_of_ne (Finset.mem_erase.1 hj).1]
      rw [← c]
      refine q_cnt _ i _ t fun j hj => ?_
      have ej : ((upd i t (s, x)).2 j) = x j := by simp [upd, Function.update_of_ne hj]
      rw [ej, cap_b H C i j ht s x (hx j).1, cap_b H C i i ht s x (hx i).1, ite_eq_right hj,
        ite_eq_left rfl, own]
      refine ⟨fun h => hi _ (hx j).1 h, fun h => ?_⟩
      have h' := lt_of_le_of_ne h (hx j).2
      rw [lo _ (hx j).1 h']
      exact beta_strict H (Ioo_subset_Icc_self (hx j).1) ti h'
    rw [e, int_lt τ i ti.1 ti.2 K', ← hn]
  refine Fin.cases ?_ (fun k => ?_) s usual
  · intro usual
    exact usual rfl (fun u hu h => beta_strict H ti (Ioo_subset_Icc_self hu) h) (fun _ _ _ => rfl)
  intro usual
  change _ = if t ≤ a then Q n K t else sh n K a
  have P := (pr_facts H C k).1
  by_cases c : t ≤ a
  · rw [ite_eq_left c]
    refine usual (ite_eq_left c) (fun u hu h => ?_) (fun u _ h => ite_eq_left (h.le.trans c))
    change _ < if u ≤ a then beta n K v u else pr n K v a k
    split
    · exact beta_strict H ti (Ioo_subset_Icc_self hu) h
    · exact ((beta_strict H).monotoneOn ti ai c).trans_lt P
  · rw [ite_eq_right c]
    have at' : a < t := not_le.1 c
    have e : ∫ x, (capPlay H C N).q i (upd i t (k.succ, x)) ∂(π τ N)
        = ∫ x : Fin N → ℝ × ℝ, min 1 ((K:ℝ) / ((cnt i a x : ℝ) + 1)) ∂(π τ N) := by
      refine integral_congr_ae ?_
      filter_upwards [m] with x hx
      set ω := upd i t (k.succ, x) with hω
      set p := pr n K v a k with hp
      have own : (capPlay H C N).b i ω = p := by
        rw [cap_b H C i i ht _ x (hx i).1, ite_eq_left rfl]
        exact ite_eq_right c
      have riv : ∀ j, j ≠ i → (capPlay H C N).b j ω
          = if (x j).1 ≤ a then beta n K v (x j).1 else p := by
        intro j hj
        rw [cap_b H C i j ht _ x (hx j).1, ite_eq_right hj]
        rfl
      have low : ∀ j, j ≠ i → (x j).1 ≤ a → (capPlay H C N).b j ω < p := by
        intro j hj h
        rw [riv j hj, ite_eq_left h]
        exact ((beta_strict H).monotoneOn (Ioo_subset_Icc_self (hx j).1) ai h).trans_lt P
      have high : ∀ j, j ≠ i → a < (x j).1 → (capPlay H C N).b j ω = p := by
        intro j hj h
        rw [riv j hj, ite_eq_right (not_le.2 h)]
      set b : Fin N → ℝ := fun j => (capPlay H C N).b j ω with hb
      have ab : above b i = 0 := by
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ => ?_)
        simp only [hb]
        by_cases hj : j = i
        · subst hj; exact lt_irrefl _
        rw [own]
        rcases le_or_gt (x j).1 a with h | h
        · exact not_lt.2 (low j hj h).le
        · rw [high j hj h]; exact lt_irrefl _
      have td : tied b i = cnt i a x + 1 := by
        have e : Finset.univ.filter (fun j => b j = b i)
            = insert i ((Finset.univ.erase i).filter fun j => a < (x j).1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, and_true, hb]
          by_cases hj : j = i
          · subst hj; simp
          rw [own]
          simp only [hj, false_or, ne_eq, not_false_eq_true, true_and]
          constructor
          · intro h
            refine not_le.1 fun le => ?_
            exact absurd h (ne_of_lt (low j hj le))
          · exact high j hj
        unfold tied cnt
        rw [e, Finset.card_insert_of_notMem (by simp)]
      change share K b i = _
      unfold share
      rw [ab, td, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    rw [e, (int_cnt τ i ai.1 ai.2 (fun m => min 1 ((K:ℝ) / ((m:ℝ) + 1)))).2, sh, ← hn]

/-- A bounded non-negative function, by signal. -/
lemma lint_of {N : ℕ} (hε : ε ∈ Icc (0:ℝ) 1) (F : Fin 7 × (Fin N → ℝ × ℝ) → ℝ)
    (hFm : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω) (c : ℝ)
    (hFc : ∀ᵐ x ∂(π τ N), ∀ s, F (s, x) ≤ c) (g : Fin 7 → ℝ)
    (hg : ∀ s, ∫ x, F (s, x) ∂(π τ N) = g s) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂(μ (sig ε) τ N) = ENNReal.ofReal (∑ s, wgt ε s * g s) := by
  haveI : IsProbabilityMeasure (sig ε) := sig_prob hε
  have bd : ∀ᵐ ω ∂(μ (sig ε) τ N), F ω ≤ c := by
    have h : MeasurePreserving (fun ω : Fin 7 × (Fin N → ℝ × ℝ) => ω.2) (μ (sig ε) τ N)
        (π τ N) := measurePreserving_snd
    filter_upwards [h.quasiMeasurePreserving.ae hFc] with ω hω
    exact hω ω.1
  have hi : Integrable F (μ (sig ε) τ N) :=
    Integrable.of_bound hFm.aestronglyMeasurable c (by
      filter_upwards [bd] with ω h
      rw [Real.norm_of_nonneg (hF0 ω)]; exact h)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hF0)]
  congr 1
  unfold μ at hi ⊢
  rw [integral_prod F hi]
  simp only [hg]
  exact int_sig hε g

include H C hε in
lemma cap_W_Pay {N : ℕ} (hn : n = N - 1) (i : Fin N) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hta : t ≠ a) :
    (capPlay H C N).W (sig ε) τ i t = ENNReal.ofReal (∑ s, wgt ε s * wn n K a s t) ∧
    (capPlay H C N).Pay (sig ε) τ i t
      = ENNReal.ofReal (∑ s, wgt ε s * (bid n K v a s t * wn n K a s t)) := by
  have ti := Ioo_subset_Icc_self ht
  set G := capPlay H C N with hG
  have hm : Measurable (fun ω => G.q i (upd i t ω)) := (G.hqm i).comp (upd_meas1 i t)
  constructor
  · refine lint_of hε (fun ω => G.q i (upd i t ω)) hm (fun _ => G.hq0 _ _) 1
      (Eventually.of_forall fun _ _ => G.hq1 _ _) _ fun s => ?_
    exact cap_inner H C hn i s ht hta
  · have eb : ∀ᵐ x ∂(π τ N), ∀ s, G.b i (upd i t (s, x)) = bid n K v a s t := by
      filter_upwards [π_ae_type τ i τ_ae_mem] with x hx s
      rw [hG, cap_b H C i i ht s x hx, ite_eq_left rfl]
    refine lint_of hε (fun ω => G.q i (upd i t ω) * G.b i (upd i t ω))
      (hm.mul ((G.bm i).comp (upd_meas1 i t)))
      (fun _ => mul_nonneg (G.hq0 _ _) (G.hB0 _ _)) (∑ s, |bid n K v a s t|) ?_ _ fun s => ?_
    · filter_upwards [eb] with x hx s
      rw [hx s]
      refine le_trans (mul_le_of_le_one_left (bid_nonneg H C s ti) (G.hq1 _ _)) ?_
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun s => |bid n K v a s t|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ s))
    · have e : ∫ x, G.q i (upd i t (s, x)) * G.b i (upd i t (s, x)) ∂(π τ N)
          = ∫ x, G.q i (upd i t (s, x)) * bid n K v a s t ∂(π τ N) := by
        refine integral_congr_ae ?_
        filter_upwards [eb] with x hx
        rw [hx s]
      rw [e, integral_mul_const, hG, cap_inner H C hn i s ht hta, mul_comm]

include hε in
/-- The deviator's win probability, from a bound on the number of rivals. -/
lemma dev_W {N : ℕ} (hK : K ≤ N - 1) (G' : Play N K (Fin 7) ℝ) (i : Fin N) (t : ℝ)
    (y : Fin 7 → ℝ) (hy : ∀ s, y s ∈ Icc (0:ℝ) 1)
    (h : ∀ s, ∀ᵐ x ∂(π τ N), G'.q i (upd i t (s, x)) ≤ if cnt i (y s) x < K then 1 else 0) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ ∑ s, wgt ε s * Q (N-1) K (y s) ∧
      G'.W (sig ε) τ i t = ENNReal.ofReal w := by
  have hm : Measurable (fun ω => G'.q i (upd i t ω)) := (G'.hqm i).comp (upd_meas1 i t)
  have e : G'.W (sig ε) τ i t = ENNReal.ofReal
      (∑ s, wgt ε s * ∫ x, G'.q i (upd i t (s, x)) ∂(π τ N)) :=
    lint_of hε (fun ω => G'.q i (upd i t ω)) hm (fun _ => G'.hq0 _ _) 1
      (Eventually.of_forall fun _ _ => G'.hq1 _ _) _ fun s => rfl
  refine ⟨_, Finset.sum_nonneg fun s _ => mul_nonneg (wgt_nonneg hε s)
    (integral_nonneg fun _ => G'.hq0 _ _), Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left ?_ (wgt_nonneg hε s), e⟩
  rw [← int_lt τ i (hy s).1 (hy s).2 hK]
  have i2 := (int_cnt τ i (hy s).1 (hy s).2 (fun m => if m < K then (1:ℝ) else 0)).1
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => G'.hq0 _ _) i2 (h s)

/-- The final comparison of real numbers into the statement. -/
lemma compare {x d w W P : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hw : 0 ≤ w) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hPW : P ≤ x * W) (h : d < x → (x - d) * w ≤ x * W - P) :
    ENNReal.ofReal x * ENNReal.ofReal w + ENNReal.ofReal P
      ≤ ENNReal.ofReal x * ENNReal.ofReal W + ENNReal.ofReal d * ENNReal.ofReal w := by
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul hd,
    ← ENNReal.ofReal_add (mul_nonneg hx hw) hP,
    ← ENNReal.ofReal_add (mul_nonneg hx hW) (mul_nonneg hd hw)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt x d with c | c
  · nlinarith [mul_le_mul_of_nonneg_right c hw]
  · have := h c; nlinarith

/-- A level `z` below the bid `d`. -/
lemma exists_z (H : Law n K v) {d : ℝ} (hd : 0 ≤ d) : ∃ z ∈ Icc (0:ℝ) 1,
    (d < v 0 ∧ z = 0) ∨ beta n K v z = d ∨ (z = 1 ∧ beta n K v 1 ≤ d) := by
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  by_cases h0 : d < v 0
  · exact ⟨0, z0, Or.inl ⟨h0, rfl⟩⟩
  by_cases h1 : beta n K v 1 ≤ d
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inr (Or.inr ⟨rfl, h1⟩)⟩
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc zero_le_one (beta_cont H)
    ⟨by rw [beta_zero H]; exact not_lt.1 h0, (not_le.1 h1).le⟩
  exact ⟨z, hz, Or.inr (Or.inl e)⟩

include H in
/-- Rivals with a type above the level bid more than `d` in a usual round. -/
lemma z_beats {d z u : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (h : (d < v 0 ∧ z = 0) ∨ beta n K v z = d ∨ (z = 1 ∧ beta n K v 1 ≤ d))
    (hu : u ∈ Ioo (0:ℝ) 1) (hzu : z < u) : d < beta n K v u := by
  have ui := Ioo_subset_Icc_self hu
  rcases h with ⟨h, -⟩ | h | ⟨h, -⟩
  · exact h.trans_le (beta_mem H ui).1
  · rw [← h]; exact beta_strict H hz ui hzu
  · linarith [hu.2]

include H C in
/-- **The play has no regret** once the capped rounds are rare enough. -/
theorem cap_noRegret {N : ℕ} (hn : n = N - 1) : ∃ ε : ℝ, ∃ hε : ε ∈ Icc (0:ℝ) 1, 0 < ε ∧
    (capPlay H C N).NoRegret (sig ε) τ v := by
  obtain ⟨ai, D0, wD⟩ := cap_facts H C
  have w := w1_pos H
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have z00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- lowest price and its level
  set pmin := beta n K v a + 1/60 * (w1 n K v * (1 - Q n K a)) with hpmin
  have pmin_le : ∀ k, pmin ≤ pr n K v a k := by
    intro k
    have mk := mu_mem k
    have : 1/60 ≤ 2/3 - mu k := by linarith [mk.2]
    have := mul_le_mul_of_nonneg_right this wD.le
    unfold pr; rw [hpmin]; linarith
  have amin : beta n K v a < pmin := by rw [hpmin]; linarith
  have min1 : pmin < beta n K v 1 := (pmin_le 0).trans_lt (pr_facts H C 0).2.2
  obtain ⟨zs, hzs, ezs⟩ := intermediate_value_Icc ai.2
    ((beta_cont H).mono (Icc_subset_Icc ai.1 le_rfl)) ⟨amin.le, min1.le⟩
  have zsi : zs ∈ Icc (0:ℝ) 1 := ⟨ai.1.trans hzs.1, hzs.2⟩
  have azs : a < zs := by
    refine lt_of_le_of_ne hzs.1 fun e => ?_
    rw [← e] at ezs
    exact absurd ezs amin.ne
  set m0 := Lo n K v a zs with hm0
  have m00 : 0 < m0 := Lo_pos H ai zsi azs.ne
  -- far from the own bid
  set r := w1 n K v * (1 - Q n K a) / 1000 with hr
  have r0 : 0 < r := by positivity
  obtain ⟨δ, δ0, uc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (beta_cont H)) (r/2) (by positivity)
  set h := min (δ/2) (min (a/2) (1 - a)) with hh
  have a0 : 0 < a := by linarith [C.mem.1]
  have h0 : 0 < h := lt_min (by positivity) (lt_min (by positivity) (by linarith [C.mem.2]))
  have hha : h < a := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hh1 : h ≤ 1 - a := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : h < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨m1, m10, far⟩ := Lo_far H ⟨a0, C.mem.2⟩ h0 hha hh1
  have qh : 0 < Q n K (a - h) := Q_pos H (by linarith) (by linarith [C.mem.2])
  set m2 := min m1 (r/2 * Q n K (a - h)) with hm2
  have m20 : 0 < m2 := lt_min m10 (by positivity)
  set m := min m0 m2 with hm
  have m_0 : 0 < m := lt_min m00 m20
  have v10 : 0 ≤ v 1 := H.h0.trans (v_le H z00 o zero_le_one)
  set ε := m / (m + v 1 + 1) with hεd
  have den : 0 < m + v 1 + 1 := by linarith
  have ε0 : 0 < ε := div_pos m_0 den
  have ε1 : ε ≤ 1 := (div_le_one den).2 (by linarith)
  have hε : ε ∈ Icc (0:ℝ) 1 := ⟨ε0.le, ε1⟩
  have εm : ε * v 1 ≤ (1 - ε) * m := by
    have e : ε * (m + v 1 + 1) = m := div_mul_cancel₀ _ den.ne'
    nlinarith
  refine ⟨ε, hε, ε0, fun i d hd G' hG' => ?_⟩
  obtain ⟨z, hz, zd⟩ := exists_z H hd
  filter_upwards [τ_ae_mem, show ∀ᵐ t ∂τ, t ≠ a from Measure.ae_ne _ _] with t ht hta
  have ti := Ioo_subset_Icc_self ht
  have vt1 : v t ≤ v 1 := v_le H ti o ti.2
  have vt0 : 0 ≤ v t := H.h0.trans (v_le H z00 ti ti.1)
  -- the deviator
  set p : Fin 6 → ℝ := pr n K v a with hp
  set y : Fin 7 → ℝ := Fin.cons z fun k => if d < p k then min z a else 1 with hy
  have yi : ∀ s, y s ∈ Icc (0:ℝ) 1 := by
    intro s
    refine Fin.cases ?_ (fun k => ?_) s
    · simpa [hy] using hz
    · simp only [hy, Fin.cons_succ]
      split
      · exact ⟨le_min hz.1 ai.1, (min_le_left _ _).trans hz.2⟩
      · exact o
  have mem : ∀ᵐ x ∂(π τ N), ∀ j : Fin N, (x j).1 ∈ Ioo (0:ℝ) 1 :=
    ae_all_iff.2 fun j => π_ae_type τ j τ_ae_mem
  have dq : ∀ s, ∀ᵐ x ∂(π τ N),
      G'.q i (upd i t (s, x)) ≤ if cnt i (y s) x < K then 1 else 0 := by
    intro s
    filter_upwards [mem] with x hx
    have c : cnt i (y s) (upd i t (s, x)).2 = cnt i (y s) x := by
      unfold cnt
      refine congrArg _ (Finset.filter_congr fun j hj => ?_)
      simp [upd, Function.update_of_ne (Finset.mem_erase.1 hj).1]
    rw [← c]
    refine dev_q hG'.1 _ fun j hj hlt => ?_
    have ej : ((upd i t (s, x)).2 j) = x j := by simp [upd, Function.update_of_ne hj]
    rw [ej] at hlt
    have eb : G'.b j (upd i t (s, x)) = bid n K v a s (x j).1 := by
      have e2 : G'.b j (upd i t (s, x)) = (capPlay H C N).b j (upd i t (s, x)) := by
        unfold Play.b; rw [hG'.2 j hj]
      rw [e2, cap_b H C i j ht s x (hx j), ite_eq_right hj]
    rw [eb]
    revert hlt
    refine Fin.cases ?_ (fun k => ?_) s
    · intro hlt
      simp only [hy, Fin.cons_zero] at hlt
      exact z_beats H hz zd (hx j) hlt
    · intro hlt
      simp only [hy, Fin.cons_succ] at hlt
      change d < if (x j).1 ≤ a then beta n K v (x j).1 else p k
      split at hlt
      · rename_i c
        split
        · rename_i c2
          refine z_beats H hz zd (hx j) ?_
          rcases min_lt_iff.1 hlt with h | h
          · exact h
          · exact absurd c2 (not_le.2 h)
        · exact c
      · linarith [(hx j).2]
  obtain ⟨wd, wd0, wdle, we⟩ := dev_W hε (hn ▸ H.hKn) G' i t y yi dq
  obtain ⟨eW, eP⟩ := cap_W_Pay H C hε hn i ht hta
  rw [we, eW, eP]
  -- numbers
  have sh0 : 0 ≤ sh n K a := Finset.sum_nonneg fun m _ =>
    mul_nonneg (pm_nonneg n m ai.1 ai.2) (le_min zero_le_one (by positivity))
  have wn0 : ∀ s, 0 ≤ wn n K a s t := by
    intro s
    refine Fin.cases ?_ (fun k => ?_) s
    · exact (Q_mem H ti).1
    · change 0 ≤ if t ≤ a then Q n K t else sh n K a
      split
      · exact (Q_mem H ti).1
      · exact sh0
  have bidv : ∀ s, bid n K v a s t ≤ v t := by
    intro s
    refine Fin.cases ?_ (fun k => ?_) s
    · exact (beta_mem H ti).2
    · change (if t ≤ a then beta n K v t else p k) ≤ v t
      split
      · exact (beta_mem H ti).2
      · rename_i c
        exact (pr_facts H C k).2.1.le.trans (v_le H ai ti (not_le.1 c).le)
  have W0 : 0 ≤ ∑ s, wgt ε s * wn n K a s t :=
    Finset.sum_nonneg fun s _ => mul_nonneg (wgt_nonneg hε s) (wn0 s)
  have P0 : 0 ≤ ∑ s, wgt ε s * (bid n K v a s t * wn n K a s t) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (wgt_nonneg hε s)
      (mul_nonneg (bid_nonneg H C s ti) (wn0 s))
  have PW : ∑ s, wgt ε s * (bid n K v a s t * wn n K a s t)
      ≤ v t * ∑ s, wgt ε s * wn n K a s t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    refine le_trans (le_of_eq (show _ = wgt ε s * (bid n K v a s t * wn n K a s t) by ring))
      (le_trans ?_ (le_of_eq (show wgt ε s * (v t * wn n K a s t) = _ by ring)))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bidv s) (wn0 s))
      (wgt_nonneg hε s)
  refine compare vt0 hd wd0 W0 P0 PW fun dv => ?_
  refine le_trans (mul_le_mul_of_nonneg_left wdle (by linarith)) ?_
  -- usual round and capped rounds separately
  set u := (v t - beta n K v t) * Q n K t with hu
  set Lz := u - (v t - d) * Q n K z with hLz
  set B : Fin 6 → ℝ := fun k => (v t - d) * (if d < p k then Q n K (min z a) else 1) with hB
  set U : Fin 6 → ℝ := fun k => if t ≤ a then u else (v t - p k) * sh n K a with hU
  have Qy : ∀ k, (v t - d) * Q n K (y k.succ) = B k := by
    intro k
    simp only [hy, Fin.cons_succ, hB]
    split
    · rfl
    · rw [Q_one H.hK1]
  have lhs : (v t - d) * ∑ s, wgt ε s * Q (N-1) K (y s)
      = (1 - ε) * ((v t - d) * Q n K z) + ε * ∑ k, wt k * B k := by
    rw [← hn, sum_wgt, mul_add, mul_left_comm, show y 0 = z by simp [hy]]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [← Qy k]; ring
  have rhs : v t * ∑ s, wgt ε s * wn n K a s t
        - ∑ s, wgt ε s * (bid n K v a s t * wn n K a s t)
      = (1 - ε) * u + ε * ∑ k, wt k * U k := by
    have e : v t * ∑ s, wgt ε s * wn n K a s t
        - ∑ s, wgt ε s * (bid n K v a s t * wn n K a s t)
        = ∑ s, wgt ε s * ((v t - bid n K v a s t) * wn n K a s t) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e, sum_wgt]
    congr 1
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    refine congrArg _ ?_
    change (v t - if t ≤ a then beta n K v t else p k) * (if t ≤ a then Q n K t else sh n K a)
      = if t ≤ a then u else (v t - p k) * sh n K a
    split <;> rfl
  rw [lhs, rhs]
  -- the loss in the usual round
  have dz : Q n K z * beta n K v z ≤ Q n K z * d := by
    rcases zd with ⟨-, e⟩ | e | ⟨e, h1⟩
    · rw [e, Q_zero H.hKn, zero_mul, zero_mul]
    · rw [e]
    · rw [e]; exact mul_le_mul_of_nonneg_left h1 (Q_mem H o).1
  have Lsplit : Lo n K v t z + (Q n K z * d - Q n K z * beta n K v z) = Lz := by
    rw [hLz, hu]; unfold Lo; ring
  have Lz0 : 0 ≤ Lz := by
    have := Lo_nonneg H ti hz
    linarith
  have u0 : 0 ≤ u := mul_nonneg (sub_nonneg.2 (beta_mem H ti).2) (Q_mem H ti).1
  have U0 : ∀ k, 0 ≤ U k := by
    intro k
    simp only [hU]
    split
    · exact u0
    · rename_i c
      exact mul_nonneg (sub_nonneg.2 ((pr_facts H C k).2.1.le.trans (v_le H ai ti (not_le.1 c).le)))
        sh0
  -- enough to bound the gain in the capped rounds
  suffices ε * (∑ k, wt k * B k - ∑ k, wt k * U k) ≤ (1 - ε) * Lz by
    have e : (1 - ε) * ((v t - d) * Q n K z) = (1 - ε) * u - (1 - ε) * Lz := by rw [hLz]; ring
    linarith
  have gain_small : ∑ k, wt k * B k - ∑ k, wt k * U k ≤ 0 →
      ε * (∑ k, wt k * B k - ∑ k, wt k * U k) ≤ (1 - ε) * Lz := fun h =>
    (mul_nonpos_of_nonneg_of_nonpos ε0.le h).trans (mul_nonneg (by linarith) Lz0)
  have loss_big : m ≤ Lz → ε * (∑ k, wt k * B k - ∑ k, wt k * U k) ≤ (1 - ε) * Lz := by
    intro h
    have Bv : ∑ k, wt k * B k ≤ v 1 := by
      have : ∀ k, wt k * B k ≤ wt k * v 1 := by
        intro k
        refine mul_le_mul_of_nonneg_left ?_ (wt_pos k).le
        have q1 : (if d < p k then Q n K (min z a) else 1) ≤ 1 := by
          split
          · exact (Q_mem H ⟨le_min hz.1 ai.1, (min_le_left _ _).trans hz.2⟩).2
          · exact le_rfl
        simp only [hB]
        exact (mul_le_of_le_one_right (by linarith) q1).trans (by linarith)
      refine (Finset.sum_le_sum fun k _ => this k).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, wt_sum, one_mul]
    have U' : 0 ≤ ∑ k, wt k * U k := Finset.sum_nonneg fun k _ => mul_nonneg (wt_pos k).le (U0 k)
    calc ε * (∑ k, wt k * B k - ∑ k, wt k * U k) ≤ ε * v 1 :=
          mul_le_mul_of_nonneg_left (by linarith) ε0.le
      _ ≤ (1 - ε) * m := εm
      _ ≤ (1 - ε) * Lz := mul_le_mul_of_nonneg_left h (by linarith)
  rcases lt_or_gt_of_ne hta with c | c
  · -- type below the cap
    by_cases cd : d < pmin
    · refine gain_small (sub_nonpos.2 (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left ?_ (wt_pos k).le))
      have dk : d < p k := cd.trans_le (pmin_le k)
      simp only [hB, hU, ite_eq_left dk, ite_eq_left c.le]
      rcases le_total z a with za | za
      · rw [min_eq_left za]
        linarith
      · rw [min_eq_right za]
        have ad : beta n K v a ≤ d := by
          rcases eq_or_lt_of_le za with e | e
          · rcases zd with ⟨-, e0⟩ | e1 | ⟨e1, h1⟩
            · linarith
            · rw [e]; exact e1.le
            · rw [e, e1]; exact h1
          · rcases zd with ⟨-, e0⟩ | e1 | ⟨e1, h1⟩
            · linarith
            · rw [← e1]; exact ((beta_strict H) ai hz e).le
            · exact ((beta_strict H).monotoneOn ai o ai.2).trans h1
        have h1 := Lo_nonneg H ti ai
        unfold Lo at h1
        rw [← hu] at h1
        have h2 := mul_le_mul_of_nonneg_right (show v t - d ≤ v t - beta n K v a by linarith)
          (Q_mem H ai).1
        linarith
    · refine loss_big ((min_le_left _ _).trans ?_)
      have zz : zs ≤ z := by
        refine ((beta_strict H).le_iff_le zsi hz).1 ?_
        rcases zd with ⟨h1, -⟩ | e | ⟨e, -⟩
        · have := (beta_mem H ai).1
          linarith
        · rw [ezs, e]; exact not_lt.1 cd
        · rw [ezs, e]; exact min1.le
      have h1 : Lo n K v a zs ≤ Lo n K v t zs := by
        have e : Lo n K v t zs - Lo n K v a zs
            = (∫ y in t..a, (v y - v t) * dQ n K y)
              + ∫ y in a..zs, ((v a - v t) * dQ n K y) := by
          have s1 : ∫ y in a..zs, ((v a - v t) * dQ n K y)
              = (∫ y in a..zs, (v y - v t) * dQ n K y)
                - ∫ y in a..zs, (v y - v a) * dQ n K y := by
            rw [← intervalIntegral.integral_sub (int_v H ai zsi _) (int_v H ai zsi _)]
            exact intervalIntegral.integral_congr fun y _ => by ring
          rw [s1, Lo_int H ti zsi, Lo_int H ai zsi,
            ← intervalIntegral.integral_add_adjacent_intervals (int_v H ti ai (v t))
              (int_v H ai zsi (v t))]
          ring
        have n1 : 0 ≤ ∫ y in t..a, (v y - v t) * dQ n K y :=
          intervalIntegral.integral_nonneg c.le fun y hy => by
            have yi : y ∈ Icc (0:ℝ) 1 := ⟨ti.1.trans hy.1, hy.2.trans ai.2⟩
            exact mul_nonneg (sub_nonneg.2 (v_le H ti yi hy.1)) (dQ_nonneg n K yi.1 yi.2)
        have n2 : 0 ≤ ∫ y in a..zs, ((v a - v t) * dQ n K y) :=
          intervalIntegral.integral_nonneg azs.le fun y hy => by
            have yi : y ∈ Icc (0:ℝ) 1 := ⟨ai.1.trans hy.1, hy.2.trans zsi.2⟩
            exact mul_nonneg (sub_nonneg.2 (v_le H ti ai c.le)) (dQ_nonneg n K yi.1 yi.2)
        linarith
      have h2 := Lo_up H ti hz zsi (c.le.trans azs.le) zz
      linarith
  · -- type above the cap
    have ta : t ∈ Icc a 1 := ⟨c.le, ti.2⟩
    by_cases cd : |d - beta n K v t| < r
    · refine gain_small (sub_nonpos.2 ?_)
      have U' : ∑ k, wt k * U k = ∑ k, wt k * ((v t - p k) * sh n K a) :=
        Finset.sum_congr rfl fun k _ => by simp only [hU, ite_eq_right (not_le.2 c)]
      rw [U']
      refine le_trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (wt_pos k).le)
        (near H C ta (d := d) (by rw [← hr]; exact cd.le) dv.le)
      simp only [hB]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      split
      · exact Q_mono H ⟨le_min hz.1 ai.1, (min_le_left _ _).trans hz.2⟩ ai (min_le_right _ _)
      · exact le_rfl
    · refine loss_big ((min_le_right _ _).trans ?_)
      have cd' : r ≤ |d - beta n K v t| := not_lt.1 cd
      rcases le_or_gt h (|z - t|) with far' | close
      · have h1 := far t ta z hz far'
        have h2 := min_le_left m1 (r/2 * Q n K (a - h))
        linarith
      · have bz : |beta n K v z - beta n K v t| < r/2 := by
          have := uc z hz t ti (by rw [Real.dist_eq]; exact close.trans hδ)
          rwa [Real.dist_eq] at this
        have zt := (abs_lt.1 close).1
        have zlow : a - h ≤ z := by linarith
        have gap : r/2 ≤ d - beta n K v z := by
          rcases zd with ⟨-, e⟩ | e | ⟨e, h1⟩
          · linarith
          · rw [← e] at cd'
            linarith
          · rw [e] at bz ⊢
            have b1 : beta n K v t ≤ beta n K v 1 := (beta_strict H).monotoneOn ti o ti.2
            rcases le_abs.1 cd' with g | g
            · have := (abs_lt.1 bz).2; linarith
            · linarith
        have ah : a - h ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [C.mem.2]⟩
        have h1 : r/2 * Q n K (a - h) ≤ (d - beta n K v z) * Q n K z :=
          mul_le_mul gap (Q_mono H ah hz zlow) qh.le (le_trans (by positivity) gap)
        have h2 := Lo_nonneg H ti hz
        have h3 := min_le_right m1 (r/2 * Q n K (a - h))
        linarith

include H in
/-- The usual equilibrium has no regret (same signal space, signal ignored). -/
theorem us_noRegret {N : ℕ} (hn : n = N - 1) {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) :
    (usPlay H N).NoRegret (sig ε) τ v := by
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have z00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  haveI : IsProbabilityMeasure (sig ε) := sig_prob hε
  intro i d hd G' hG'
  obtain ⟨z, hz, zd⟩ := exists_z H hd
  filter_upwards [τ_ae_mem] with t ht
  have ti := Ioo_subset_Icc_self ht
  have vt0 : 0 ≤ v t := H.h0.trans (v_le H z00 ti ti.1)
  have K' : K ≤ N - 1 := hn ▸ H.hKn
  set G := usPlay H N with hG
  have eb : ∀ (j : Fin N) (s : Fin 7) (x : Fin N → ℝ × ℝ), (x j).1 ∈ Ioo (0:ℝ) 1 →
      G.b j (upd i t (s, x)) = beta n K v (if j = i then t else (x j).1) := by
    intro j s x hj
    by_cases h : j = i
    · subst h
      simp [hG, usPlay, mkPlay, Play.b, usB, upd, clamp_eq ht]
    · simp [hG, usPlay, mkPlay, Play.b, usB, upd, Function.update_of_ne h, clamp_eq hj, h]
  have m : ∀ᵐ x ∂(π τ N), ∀ j : Fin N, (x j).1 ∈ Ioo (0:ℝ) 1 ∧ (x j).1 ≠ t :=
    ae_all_iff.2 fun j => π_ae_type τ j (τ_ae_mem.and (Measure.ae_ne _ _))
  have inner : ∀ s, ∫ x, G.q i (upd i t (s, x)) ∂(π τ N) = Q n K t := by
    intro s
    have e : ∫ x, G.q i (upd i t (s, x)) ∂(π τ N)
        = ∫ x : Fin N → ℝ × ℝ, (if cnt i t x < K then (1:ℝ) else 0) ∂(π τ N) := by
      refine integral_congr_ae ?_
      filter_upwards [m] with x hx
      have c : cnt i t (upd i t (s, x)).2 = cnt i t x := by
        unfold cnt
        refine congrArg _ (Finset.filter_congr fun j hj => ?_)
        simp [upd, Function.update_of_ne (Finset.mem_erase.1 hj).1]
      rw [← c]
      refine q_cnt _ i _ t fun j hj => ?_
      have ej : ((upd i t (s, x)).2 j) = x j := by simp [upd, Function.update_of_ne hj]
      rw [ej, eb j s x (hx j).1, eb i s x (hx i).1, ite_eq_right hj, ite_eq_left rfl]
      exact ⟨fun h => beta_strict H ti (Ioo_subset_Icc_self (hx j).1) h,
        fun h => beta_strict H (Ioo_subset_Icc_self (hx j).1) ti (lt_of_le_of_ne h (hx j).2)⟩
    rw [e, int_lt τ i ti.1 ti.2 K', ← hn]
  have hm : Measurable (fun ω => G.q i (upd i t ω)) := (G.hqm i).comp (upd_meas1 i t)
  have sumc : ∀ c : ℝ, ∑ s, wgt ε s * c = c := by
    intro c
    rw [sum_wgt, ← Finset.sum_mul, wt_sum]; ring
  have eW : G.W (sig ε) τ i t = ENNReal.ofReal (Q n K t) := by
    refine (lint_of hε (fun ω => G.q i (upd i t ω)) hm (fun _ => G.hq0 _ _) 1
      (Eventually.of_forall fun _ _ => G.hq1 _ _) _ inner).trans (by rw [sumc])
  have eP : G.Pay (sig ε) τ i t = ENNReal.ofReal (beta n K v t * Q n K t) := by
    have ebb : ∀ᵐ x ∂(π τ N), ∀ s, G.b i (upd i t (s, x)) = beta n K v t := by
      filter_upwards [π_ae_type τ i τ_ae_mem] with x hx s
      rw [eb i s x hx, ite_eq_left rfl]
    refine (lint_of hε (fun ω => G.q i (upd i t ω) * G.b i (upd i t ω))
      (hm.mul ((G.bm i).comp (upd_meas1 i t)))
      (fun _ => mul_nonneg (G.hq0 _ _) (G.hB0 _ _)) (beta n K v t) ?_
      (fun _ => beta n K v t * Q n K t) fun s => ?_).trans (by rw [sumc])
    · filter_upwards [ebb] with x hx s
      rw [hx s]
      exact mul_le_of_le_one_left (beta_nonneg H ti) (G.hq1 _ _)
    · have e : ∫ x, G.q i (upd i t (s, x)) * G.b i (upd i t (s, x)) ∂(π τ N)
          = ∫ x, G.q i (upd i t (s, x)) * beta n K v t ∂(π τ N) := by
        refine integral_congr_ae ?_
        filter_upwards [ebb] with x hx
        rw [hx s]
      rw [e, integral_mul_const, inner, mul_comm]
  have mem : ∀ᵐ x ∂(π τ N), ∀ j : Fin N, (x j).1 ∈ Ioo (0:ℝ) 1 :=
    ae_all_iff.2 fun j => π_ae_type τ j τ_ae_mem
  have dq : ∀ s, ∀ᵐ x ∂(π τ N), G'.q i (upd i t (s, x)) ≤ if cnt i z x < K then 1 else 0 := by
    intro s
    filter_upwards [mem] with x hx
    have c : cnt i z (upd i t (s, x)).2 = cnt i z x := by
      unfold cnt
      refine congrArg _ (Finset.filter_congr fun j hj => ?_)
      simp [upd, Function.update_of_ne (Finset.mem_erase.1 hj).1]
    rw [← c]
    refine dev_q hG'.1 _ fun j hj hlt => ?_
    have ej : ((upd i t (s, x)).2 j) = x j := by simp [upd, Function.update_of_ne hj]
    rw [ej] at hlt
    have e2 : G'.b j (upd i t (s, x)) = G.b j (upd i t (s, x)) := by
      unfold Play.b; rw [hG'.2 j hj]
    rw [e2, eb j s x (hx j), ite_eq_right hj]
    exact z_beats H hz zd (hx j) hlt
  obtain ⟨wd, wd0, wdle, we⟩ := dev_W hε K' G' i t (fun _ => z) (fun _ => hz) dq
  rw [sumc, ← hn] at wdle
  have q0 := (Q_mem H ti).1
  have b0 := beta_nonneg H ti
  have bv := (beta_mem H ti).2
  rw [we, eW, eP]
  refine compare vt0 hd wd0 q0 (mul_nonneg b0 q0) (mul_le_mul_of_nonneg_right bv q0) fun dv => ?_
  refine le_trans (mul_le_mul_of_nonneg_left wdle (by linarith)) ?_
  have dz : Q n K z * beta n K v z ≤ Q n K z * d := by
    rcases zd with ⟨-, e⟩ | e | ⟨e, h1⟩
    · rw [e, Q_zero H.hKn, zero_mul, zero_mul]
    · rw [e]
    · rw [e]; exact mul_le_mul_of_nonneg_left h1 (Q_mem H o).1
  have h1 := Lo_nonneg H ti hz
  unfold Lo at h1
  linarith

end Main

/-! ### The theorem -/

/-- The usual equilibrium bid with `N` bidders and `K` items. -/
noncomputable abbrev bne (N K : ℕ) (v : ℝ → ℝ) : ℝ → ℝ := beta (N-1) K v

/-- **The usual no-regret play is never unique** with `K ≥ 2` items.  For every `N > K` and every
continuous strictly increasing `v` on [0,1] with `v 0 ≥ 0` there is a public signal (independent
of the types, seven values) and two plays with even ties, both without regret: the usual
equilibrium `H` (everybody bids `bne`), and `G`, in which with positive probability some bid
differs from the equilibrium bid. -/
theorem not_unique (N K : ℕ) (hK : 2 ≤ K) (hKN : K < N) (v : ℝ → ℝ)
    (hc : ContinuousOn v (Icc 0 1)) (hm : StrictMonoOn v (Icc 0 1)) (h0 : 0 ≤ v 0) :
    ∃ (σ : Measure (Fin 7)) (_ : IsProbabilityMeasure σ) (G H : Play N K (Fin 7) ℝ),
      G.NoRegret σ τ v ∧ H.NoRegret σ τ v ∧
      (∀ i, ∀ ω : Fin 7 × (Fin N → ℝ × ℝ), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 →
        H.b i ω = bne N K v (ω.2 i).1) ∧
      (∀ ω i, G.q i ω = share K (fun j => G.b j ω) i) ∧
      (∀ ω i, H.q i ω = share K (fun j => H.b j ω) i) ∧
      0 < μ σ τ N {ω | ∃ i, G.b i ω ≠ bne N K v (ω.2 i).1} := by
  have L : Law (N-1) K v := ⟨hK, by omega, hc, hm, h0⟩
  obtain ⟨a, C⟩ := exists_cap L
  obtain ⟨ε, hε, ε0, nr⟩ := cap_noRegret L C (N := N) rfl
  haveI : IsProbabilityMeasure (sig ε) := sig_prob hε
  refine ⟨sig ε, inferInstance, capPlay L C N, usPlay L N, nr, us_noRegret L rfl hε,
    fun i ω h => ?_, fun ω i => rfl, fun ω i => rfl, ?_⟩
  · simp [usPlay, mkPlay, Play.b, usB, clamp_eq h]
  obtain ⟨ai, D0, wD⟩ := cap_facts L C
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have P := pr_facts L C 0
  obtain ⟨zs, hzs, ezs⟩ := intermediate_value_Icc ai.2
    ((beta_cont L).mono (Icc_subset_Icc ai.1 le_rfl)) ⟨P.1.le, P.2.2.le⟩
  have zsi : zs ∈ Icc (0:ℝ) 1 := ⟨ai.1.trans hzs.1, hzs.2⟩
  have zs1 : zs < 1 := by
    refine lt_of_le_of_ne zsi.2 fun e => ?_
    rw [e] at ezs
    exact absurd ezs P.2.2.ne'
  have i0 : Fin N := ⟨0, by omega⟩
  set E : Set (Fin 7 × (Fin N → ℝ × ℝ)) :=
    {(1 : Fin 7)} ×ˢ ((fun x => (x i0).1) ⁻¹' Ioo zs 1) with hE
  have sub : E ⊆ {ω | ∃ i, (capPlay L C N).b i ω ≠ bne N K v (ω.2 i).1} := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    refine ⟨i0, fun e => ?_⟩
    have s1 : s = 1 := hs
    have xi : (x i0).1 ∈ Ioo (0:ℝ) 1 := ⟨zsi.1.trans_lt hx.1, hx.2⟩
    have na : ¬ (x i0).1 ≤ a := not_le.2 (hzs.1.trans_lt hx.1)
    have eb : (capPlay L C N).b i0 (s, x) = pr (N-1) K v a 0 := by
      subst s1
      change bid (N-1) K v a (Fin.succ 0) (clamp (x i0).1) = _
      rw [clamp_eq xi]
      exact ite_eq_right na
    have lt := beta_strict L zsi (Ioo_subset_Icc_self xi) hx.1
    rw [eb] at e
    change pr (N-1) K v a 0 = beta (N-1) K v (x i0).1 at e
    linarith
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [hE, μ, Measure.prod_prod]
  refine ENNReal.mul_pos (ne_of_gt ?_) (ne_of_gt ?_)
  · have w1' : 0 < wgt ε 1 := by
      change 0 < ε * wt 0
      exact mul_pos ε0 (wt_pos 0)
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 w1') ?_
    unfold sig
    rw [Measure.finsetSum_apply]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ 1))
    simp
  · have h : MeasurePreserving (fun x : Fin N → ℝ × ℝ => (x i0).1) (π τ N) τ := by
      have h1 : MeasurePreserving Prod.fst (ν τ) τ := by unfold ν; exact measurePreserving_fst
      exact h1.comp (measurePreserving_eval (fun _ : Fin N => ν τ) i0)
    rw [h.measure_preimage measurableSet_Ioo.nullMeasurableSet, τ,
      Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo zsi.1 le_rfl), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)

end Gen
