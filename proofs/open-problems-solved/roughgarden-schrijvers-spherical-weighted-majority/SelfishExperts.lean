import Mathlib

/-!
Roughgarden & Schrijvers, "Online Prediction with Selfish Experts" (arXiv 1702.03615).
Deterministic weighted majority with multiplicative updates.

1. `spherical_lower`: with the paper's spherical rule (2) the loss factor `2 + √2` of
   Theorem 12 cannot be improved.
2. `upper_bound`: a general upper bound; `spherical_upper` recovers Theorem 12's constant.
3. `better_rule`: an explicit strictly proper rule with factor `< 16/5 < 2 + √2`.
-/

open Real Finset

namespace SelfishExperts

/-- Absolute loss of a report `p` when the outcome is `r`. -/
def loss (p : ℝ) (r : Bool) : ℝ := |p - (if r then 1 else 0)|

variable {n : ℕ}

/-- Weights after `t` rounds under the update factor `f(p,r)`; all start at `1`. -/
def wt (f : ℝ → Bool → ℝ) (p : ℕ → Fin n → ℝ) (r : ℕ → Bool) : ℕ → Fin n → ℝ
  | 0, _ => 1
  | t + 1, i => wt f p r t i * f (p t i) (r t)

/-- The deterministic weighted majority prediction (paper, Section 1). -/
noncomputable def pred (f : ℝ → Bool → ℝ) (p : ℕ → Fin n → ℝ) (r : ℕ → Bool) (t : ℕ) : Bool :=
  decide (∑ i, wt f p r t i * (1 - p t i) ≤ ∑ i, wt f p r t i * p t i)

/-- Number of mistakes of the algorithm in the first `T` rounds. -/
noncomputable def mistakes (f : ℝ → Bool → ℝ) (p : ℕ → Fin n → ℝ) (r : ℕ → Bool) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, if pred f p r t = r t then 0 else 1

/-- Total absolute loss of expert `i`. -/
def total (p : ℕ → Fin n → ℝ) (r : ℕ → Bool) (T : ℕ) (i : Fin n) : ℝ :=
  ∑ t ∈ range T, loss (p t i) (r t)

/-- The spherical weight update, formula (2) of the paper. -/
noncomputable def fsp (η p : ℝ) (r : Bool) : ℝ :=
  1 - η * (1 - (1 - loss p r) / sqrt (p ^ 2 + (1 - p) ^ 2))

/-- The spherical penalty as a function of the loss. -/
noncomputable def gsp (s : ℝ) : ℝ := 1 - (1 - s) / sqrt (s ^ 2 + (1 - s) ^ 2)

lemma fsp_eq (η p : ℝ) (r : Bool) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    fsp η p r = 1 - η * gsp (loss p r) := by
  cases r
  · simp [fsp, gsp, loss, abs_of_nonneg h0]
  · have : loss p true = 1 - p := by
      simp [loss, abs_of_nonpos (show p - 1 ≤ 0 by linarith)]
    simp only [fsp, gsp, this]
    ring_nf

lemma sq_pos' (s : ℝ) : 0 < s ^ 2 + (1 - s) ^ 2 := by nlinarith [sq_nonneg (2 * s - 1)]

lemma gsp_zero : gsp 0 = 0 := by norm_num [gsp]
lemma gsp_one : gsp 1 = 1 := by norm_num [gsp]

lemma gsp_half : gsp (1 / 2) = 1 - sqrt 2 / 2 := by
  have h2 : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num)
  have : sqrt ((1 / 2 : ℝ) ^ 2 + (1 - 1 / 2) ^ 2) = sqrt 2 / 2 := by
    rw [sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]; nlinarith
  have hs : sqrt 2 ≠ 0 := by positivity
  rw [gsp, this]; field_simp; nlinarith

lemma sqrt2_bounds : 1.414 < sqrt 2 ∧ sqrt 2 < 1.415 :=
  ⟨by rw [lt_sqrt (by norm_num)]; norm_num, by rw [sqrt_lt' (by norm_num)]; norm_num⟩

lemma gsp_le_one (s : ℝ) (h : s ≤ 1) : gsp s ≤ 1 := by
  have : 0 ≤ (1 - s) / sqrt (s ^ 2 + (1 - s) ^ 2) :=
    div_nonneg (by linarith) (sqrt_nonneg _)
  unfold gsp; linarith

lemma gsp_nonneg (s : ℝ) (h : s ≤ 1) (h0 : 0 ≤ s) : 0 ≤ gsp s := by
  have hq : 0 < sqrt (s ^ 2 + (1 - s) ^ 2) := sqrt_pos.2 (sq_pos' s)
  have : (1 - s) / sqrt (s ^ 2 + (1 - s) ^ 2) ≤ 1 := by
    rw [div_le_one hq]
    apply le_sqrt_of_sq_le; nlinarith
  unfold gsp; linarith

/-- `gsp s ≤ s`. -/
lemma gsp_le (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : gsp s ≤ s := by
  have hq : 0 < sqrt (s ^ 2 + (1 - s) ^ 2) := sqrt_pos.2 (sq_pos' s)
  have hq1 : sqrt (s ^ 2 + (1 - s) ^ 2) ≤ 1 := by
    rw [sqrt_le_one]; nlinarith
  have : 1 - s ≤ (1 - s) / sqrt (s ^ 2 + (1 - s) ^ 2) := by
    rw [le_div_iff₀ hq]; nlinarith
  unfold gsp; linarith

/-- The tangent of `gsp` at `1/2` passes through `(1,1)` and lies below `gsp`. -/
lemma gsp_line (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (1 - sqrt 2 / 2) + sqrt 2 * (s - 1 / 2) ≤ gsp s := by
  have h2 : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num)
  have hq : 0 < sqrt (s ^ 2 + (1 - s) ^ 2) := sqrt_pos.2 (sq_pos' s)
  have hqq := mul_self_sqrt (sq_pos' s).le
  -- `1 ≤ √2 · √(s² + (1-s)²)`
  have key : 1 ≤ sqrt 2 * sqrt (s ^ 2 + (1 - s) ^ 2) := by
    have : 1 ≤ (sqrt 2 * sqrt (s ^ 2 + (1 - s) ^ 2)) ^ 2 := by
      rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt (sq_pos' s).le]
      nlinarith [sq_nonneg (2 * s - 1)]
    nlinarith [mul_nonneg (sqrt_nonneg 2) (sqrt_nonneg (s ^ 2 + (1 - s) ^ 2))]
  have : (1 - s) / sqrt (s ^ 2 + (1 - s) ^ 2) ≤ sqrt 2 * (1 - s) := by
    rw [div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0:ℝ) ≤ 1 - s)]
  unfold gsp; nlinarith

/-! ### Lower bound -/

/-- Penalty of the other experts when expert `0` is right. -/
noncomputable def b1 (N : ℕ) : ℝ := 1 / 2 + 2 / N

/-- Weights of expert `0` and of each of the other `N` experts along the instance. -/
noncomputable def st (η : ℝ) (N : ℕ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | t + 1 =>
    let w := st η N t
    if w.2 ≤ w.1 then (w.1 * (1 - η * gsp 1), w.2 * (1 - η * gsp (1 / 2)))
    else (w.1 * (1 - η * gsp 0), w.2 * (1 - η * gsp (b1 N)))

noncomputable def rep (η : ℝ) (N : ℕ) (t : ℕ) (i : Fin (N + 1)) : ℝ :=
  if (st η N t).2 ≤ (st η N t).1 then (if i = 0 then 1 else 1 / 2)
  else (if i = 0 then 0 else b1 N)

/-- Number of rounds in which expert `0` is wrong. -/
noncomputable def cnt (η : ℝ) (N T : ℕ) : ℕ :=
  ((range T).filter fun t => (st η N t).2 ≤ (st η N t).1).card

section
variable (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 2) (N : ℕ) (hN : 4 ≤ N)
include hN

lemma b1_bounds : 1 / 2 < b1 N ∧ b1 N ≤ 1 := by
  have : (4:ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 2 / (N:ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : 0 < 2 / (N:ℝ) := div_pos (by norm_num) (by linarith)
  unfold b1; constructor <;> linarith

lemma rep_mem (t i) : 0 ≤ rep η N t i ∧ rep η N t i ≤ 1 := by
  obtain ⟨h1, h2⟩ := b1_bounds N hN
  unfold rep; split_ifs <;> constructor <;> linarith

include hη0 hη1

/-- The weight of expert `0` stays within a factor of the others' weight. -/
lemma inv_st (t : ℕ) : 0 < (st η N t).1 ∧ 0 < (st η N t).2 ∧
    (st η N t).2 ≤ 2 * (st η N t).1 ∧ (st η N t).1 ≤ 2 * (st η N t).2 := by
  obtain ⟨hb1, hb2⟩ := b1_bounds N hN
  have hg0 := gsp_nonneg (b1 N) hb2 (by linarith)
  have hg1 := gsp_le_one (b1 N) hb2
  have hk0 := gsp_nonneg (1/2) (by norm_num) (by norm_num)
  have hk1 := gsp_le_one (1/2) (by norm_num)
  have ek0 : (0:ℝ) < 1 - η * gsp (1/2) := by nlinarith
  have ek1 : 1 - η * gsp (1/2) ≤ 1 := by nlinarith
  have eg0 : (1:ℝ)/2 ≤ 1 - η * gsp (b1 N) := by nlinarith
  have eg1 : 1 - η * gsp (b1 N) ≤ 1 := by nlinarith
  induction t with
  | zero => norm_num [st]
  | succ t ih =>
    obtain ⟨p1, p2, q1, q2⟩ := ih
    simp only [st]
    split_ifs with h
    · simp only [gsp_one, mul_one]
      have e1 : (0:ℝ) < 1 - η := by linarith
      refine ⟨mul_pos p1 e1, mul_pos p2 ek0, ?_, ?_⟩
      · have : (st η N t).2 * (1 - η * gsp (1/2)) ≤ (st η N t).1 * 1 :=
          mul_le_mul h ek1 ek0.le p1.le
        nlinarith
      · have h1 : (st η N t).1 * (1 - η) ≤ 2 * (st η N t).2 * (1 - η) :=
          mul_le_mul_of_nonneg_right q2 e1.le
        have h2 : 1 - η ≤ 1 - η * gsp (1/2) := by nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 p2.le
        linarith
    · simp only [gsp_zero, mul_zero, sub_zero, mul_one]
      push Not at h
      refine ⟨p1, mul_pos p2 (by linarith), ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left eg1 p2.le
        linarith
      · have := mul_le_mul_of_nonneg_left eg0 p2.le
        linarith

lemma wt_eq (t : ℕ) (i : Fin (N + 1)) :
    wt (fsp η) (rep η N) (fun _ => false) t i
      = if i = 0 then (st η N t).1 else (st η N t).2 := by
  induction t with
  | zero => simp [wt, st]
  | succ t ih =>
    obtain ⟨m0, m1⟩ := rep_mem η N hN t i
    have hl : loss (rep η N t i) false = rep η N t i := by simp [loss, abs_of_nonneg m0]
    rw [wt, ih, fsp_eq η _ _ m0 m1, hl]
    by_cases h : (st η N t).2 ≤ (st η N t).1 <;> by_cases hi : i = 0 <;>
      simp [st, rep, h, hi]

/-- On the instance the algorithm errs in every round. -/
lemma pred_true (t : ℕ) : pred (fsp η) (rep η N) (fun _ => false) t = true := by
  obtain ⟨p1, p2, q1, q2⟩ := inv_st η hη0 hη1 N hN t
  have hN' : (4:ℝ) ≤ N := by exact_mod_cast hN
  unfold pred
  rw [decide_eq_true_eq]
  simp only [wt_eq η hη0 hη1 N hN]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, rep]
  split_ifs with h
  · nlinarith
  · have e : (N:ℝ) * b1 N = N / 2 + 2 := by unfold b1; field_simp
    have e1 : (N:ℝ) * ((st η N t).2 * b1 N) = (N/2 + 2) * (st η N t).2 := by
      rw [← e]; ring
    have e2 : (N:ℝ) * ((st η N t).2 * (1 - b1 N)) = (N/2 - 2) * (st η N t).2 := by
      have : (N:ℝ) * (1 - b1 N) = N/2 - 2 := by rw [mul_sub, e]; ring
      rw [← this]; ring
    rw [e1, e2]; nlinarith

/-- Expert `0` is wrong only in about a `gsp (b1 N)` fraction of the rounds. -/
lemma cnt_le (T : ℕ) : (cnt η N T : ℝ) ≤ gsp (b1 N) * T + log 2 / η := by
  obtain ⟨hb1, hb2⟩ := b1_bounds N hN
  set β := gsp (b1 N) with hβ
  have hβ0 : 0 ≤ β := gsp_nonneg (b1 N) hb2 (by linarith)
  have hβ1 : β ≤ 1 := gsp_le_one (b1 N) hb2
  have hk0 := gsp_nonneg (1/2) (by norm_num) (by norm_num)
  have hk1 := gsp_le_one (1/2) (by norm_num)
  have ek0 : (0:ℝ) < 1 - η * gsp (1/2) := by nlinarith
  have eg0 : (0:ℝ) < 1 - η * β := by nlinarith
  set L := -log (1 - η) with hL
  set G := -log (1 - η * β) with hG
  have hLη : η ≤ L := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < 1 - η by linarith); linarith
  have hG0 : 0 ≤ G := by
    have := log_nonpos eg0.le (show 1 - η * β ≤ 1 by nlinarith); linarith
  have hGL : G ≤ β * L := by
    have h := rpow_one_add_le_one_add_mul_self (s := -η) (by linarith) hβ0 hβ1
    have h' := log_le_log (rpow_pos_of_pos (by linarith) β) h
    rw [log_rpow (by linarith)] at h'
    have e1 : (1:ℝ) + -η = 1 - η := by ring
    have e2 : 1 + β * -η = 1 - η * β := by ring
    rw [e1, e2] at h'
    simp only [hG, hL]; linarith
  -- potential: `log (w₀ / w)` is at most `T·G - cnt·L`
  have key : ∀ T, log (st η N T).1 - log (st η N T).2 ≤ T * G - cnt η N T * L := by
    intro T
    induction T with
    | zero => simp [st, cnt]
    | succ T ih =>
      obtain ⟨p1, p2, -, -⟩ := inv_st η hη0 hη1 N hN T
      have hc : (cnt η N (T+1) : ℝ)
          = cnt η N T + if (st η N T).2 ≤ (st η N T).1 then 1 else 0 := by
        unfold cnt
        rw [range_add_one, filter_insert]
        split_ifs with h
        · rw [card_insert_of_notMem (by simp)]; push_cast; ring
        · simp
      rw [hc]
      simp only [st]
      split_ifs with h
      · simp only [gsp_one, mul_one]
        rw [log_mul p1.ne' (by linarith : (0:ℝ) < 1 - η).ne', log_mul p2.ne' ek0.ne']
        have hKG : -log (1 - η * gsp (1/2)) ≤ G := by
          have hmono : gsp (1/2) ≤ β := by
            have hq : gsp (1/2) ≤ gsp (b1 N) := by
              -- the line through `gsp` at `1/2` is increasing
              have := gsp_line (b1 N) (by linarith) hb2
              have h2 : 0 ≤ sqrt 2 * (b1 N - 1/2) :=
                mul_nonneg (sqrt_nonneg _) (by linarith)
              rw [gsp_half]; linarith
            exact hq
          have := log_le_log eg0 (show 1 - η * β ≤ 1 - η * gsp (1/2) by nlinarith)
          simp only [hG]; linarith
        push_cast
        simp only [hL] at ih ⊢
        nlinarith
      · simp only [gsp_zero, mul_zero, sub_zero, mul_one, ← hβ]
        rw [log_mul p2.ne' eg0.ne']
        push_cast
        simp only [hG] at ih ⊢
        nlinarith
  obtain ⟨p1, p2, q1, -⟩ := inv_st η hη0 hη1 N hN T
  have hlow : -log 2 ≤ log (st η N T).1 - log (st η N T).2 := by
    have := log_le_log p2 q1
    rw [log_mul two_ne_zero p1.ne'] at this; linarith
  have h1 := key T
  have h2 : (cnt η N T : ℝ) * L ≤ log 2 + T * (β * L) := by
    have := mul_le_mul_of_nonneg_left hGL (Nat.cast_nonneg (α := ℝ) T)
    linarith
  have hL0 : 0 < L := lt_of_lt_of_le hη0 hLη
  have h3 : (cnt η N T : ℝ) ≤ β * T + log 2 / L := by
    have e : β * T + log 2 / L = (log 2 + T * (β * L)) / L := by field_simp; ring
    rw [e, le_div_iff₀ hL0]; exact h2
  have h4 : log 2 / L ≤ log 2 / η :=
    div_le_div_of_nonneg_left (log_nonneg one_le_two) hη0 hLη
  linarith

lemma total_zero (T : ℕ) : total (rep η N) (fun _ => false) T 0 = cnt η N T := by
  unfold total cnt
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun t _ => ?_
  unfold loss rep
  split_ifs <;> simp_all

lemma mistakes_eq (T : ℕ) : mistakes (fsp η) (rep η N) (fun _ => false) T = T := by
  simp [mistakes, pred_true η hη0 hη1 N hN]

end

/-- **The constant `2 + √2` of Theorem 12 is tight.** For every learning rate `η ∈ (0,1/2)`,
every factor `α < 2 + √2` and every additive constant `C`, there are experts, reports in `[0,1]`
and outcomes on which weighted majority with the spherical rule makes more than
`α · (loss of the best expert) + C` mistakes. -/
theorem spherical_lower (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 2) (α C : ℝ) (hα : α < 2 + sqrt 2) :
    ∃ (n : ℕ) (p : ℕ → Fin n → ℝ) (r : ℕ → Bool) (T : ℕ) (i : Fin n),
      (∀ t j, 0 ≤ p t j ∧ p t j ≤ 1) ∧ α * total p r T i + C < mistakes (fsp η) p r T := by
  -- it suffices to treat `α ∈ [1, 2+√2)`
  obtain ⟨h14, h15⟩ := sqrt2_bounds
  set α' := max α 1 with hα'
  have hα1 : 1 ≤ α' := le_max_right _ _
  have hα2 : α' < 2 + sqrt 2 := max_lt hα (by linarith)
  have h2 : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt (by norm_num)
  have hk : α' * gsp (1/2) < 1 := by
    rw [gsp_half]
    have : (2 + sqrt 2) * (1 - sqrt 2 / 2) = 1 := by nlinarith
    calc α' * (1 - sqrt 2 / 2) < (2 + sqrt 2) * (1 - sqrt 2 / 2) :=
          mul_lt_mul_of_pos_right hα2 (by linarith)
      _ = 1 := this
  -- continuity: choose `N` with `α' · gsp (b1 N) < 1`
  have hcont : ContinuousAt gsp (1/2) := by
    have hn : Continuous fun s : ℝ => 1 - s := continuous_const.sub continuous_id
    have hd : Continuous fun s : ℝ => sqrt (s ^ 2 + (1 - s) ^ 2) :=
      ((continuous_id.pow 2).add (hn.pow 2)).sqrt
    have : ContinuousAt (fun s : ℝ => 1 - (1 - s) / sqrt (s ^ 2 + (1 - s) ^ 2)) (1/2) :=
      continuousAt_const.sub
        (hn.continuousAt.div hd.continuousAt (sqrt_pos.2 (sq_pos' _)).ne')
    exact this
  have hb : Filter.Tendsto b1 Filter.atTop (nhds (1/2)) := by
    have : Filter.Tendsto (fun N : ℕ => (1:ℝ)/2 + 2 / N) Filter.atTop (nhds (1/2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
    rw [add_zero] at this
    exact this
  have hev : ∀ᶠ N in Filter.atTop, α' * gsp (b1 N) < 1 :=
    ((hcont.tendsto.comp hb).const_mul α').eventually_lt_const hk
  obtain ⟨N, hN1, hN4⟩ := (hev.and (Filter.eventually_ge_atTop 4)).exists
  set δ := 1 - α' * gsp (b1 N) with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨T, hT⟩ := exists_nat_gt ((α' * (log 2 / η) + |C|) / δ)
  refine ⟨N+1, rep η N, fun _ => false, T, 0, fun t j => rep_mem η N hN4 t j, ?_⟩
  rw [mistakes_eq η hη0 hη1 N hN4, total_zero η hη0 hη1 N hN4]
  have hc := cnt_le η hη0 hη1 N hN4 T
  have h1 : α * (cnt η N T : ℝ) ≤ α' * (gsp (b1 N) * T + log 2 / η) :=
    mul_le_mul (le_max_left _ _) hc (Nat.cast_nonneg _) (by linarith)
  have h3 : α' * (log 2 / η) + |C| < T * δ := (div_lt_iff₀ hδ0).1 hT
  have h4 := le_abs_self C
  rw [hδ] at h3
  nlinarith

/-! ### General upper bound -/

lemma neg_log_le (η x : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x * log (1 - η) ≤ log (1 - η * x) := by
  have h := rpow_one_add_le_one_add_mul_self (s := -η) (by linarith) h0 h1
  have h' := log_le_log (rpow_pos_of_pos (by linarith) x) h
  rw [log_rpow (by linarith)] at h'
  have e1 : (1:ℝ) + -η = 1 - η := by ring
  have e2 : 1 + x * -η = 1 - η * x := by ring
  rwa [e1, e2] at h'

/-- If `0 ≤ g s ≤ s` and `g` lies above a line of nonnegative slope with value `k` at `1/2`,
weighted majority with factor `1 - η g(loss)` makes at most
`(1/k)·(-log(1-η)/η)·(expert loss) + log n/(η k)` mistakes. -/
theorem upper_bound (g : ℝ → ℝ) (k m : ℝ) (hk : 0 < k) (hm : 0 ≤ m)
    (hg : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ g s ∧ g s ≤ s)
    (hline : ∀ s, 0 ≤ s → s ≤ 1 → k + m * (s - 1/2) ≤ g s)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1/2)
    (p : ℕ → Fin n → ℝ) (r : ℕ → Bool) (hp : ∀ t j, 0 ≤ p t j ∧ p t j ≤ 1)
    (T : ℕ) (i : Fin n) :
    mistakes (fun q b => 1 - η * g (loss q b)) p r T
      ≤ (-log (1 - η) / η) * total p r T i / k + log n / (η * k) := by
  set f : ℝ → Bool → ℝ := fun q b => 1 - η * g (loss q b) with hf
  have hloss : ∀ t j, 0 ≤ loss (p t j) (r t) ∧ loss (p t j) (r t) ≤ 1 := by
    intro t j
    refine ⟨abs_nonneg _, ?_⟩
    obtain ⟨a, b⟩ := hp t j
    unfold loss; rw [abs_le]; split_ifs <;> constructor <;> linarith
  have hfac : ∀ t j, 1/2 ≤ f (p t j) (r t) := by
    intro t j
    obtain ⟨a, b⟩ := hloss t j
    obtain ⟨c, d⟩ := hg _ a b
    simp only [hf]; nlinarith
  have hpos : ∀ t j, 0 < wt f p r t j := by
    intro t
    induction t with
    | zero => intro j; simp [wt]
    | succ t ih =>
      intro j; rw [wt]
      exact mul_pos (ih j) (lt_of_lt_of_le (by norm_num) (hfac t j))
  -- the potential
  have hstep : ∀ t, ∑ j, wt f p r (t+1) j
      ≤ (∑ j, wt f p r t j) * exp (-(η * k * if pred f p r t = r t then 0 else 1)) := by
    intro t
    split_ifs with h
    · simp only [mul_zero, neg_zero, exp_zero, mul_one]
      refine sum_le_sum fun j _ => ?_
      rw [wt]
      obtain ⟨a, b⟩ := hloss t j
      obtain ⟨c, d⟩ := hg _ a b
      exact mul_le_of_le_one_right (hpos t j).le (by simp only [hf]; nlinarith)
    · have hwrong : 0 ≤ ∑ j, wt f p r t j * (loss (p t j) (r t) - 1/2) := by
        have e : ∀ j, wt f p r t j * (loss (p t j) (r t) - 1/2)
            = (if r t then -1 else 1) *
              ((wt f p r t j * p t j - wt f p r t j * (1 - p t j)) / 2) := by
          intro j
          obtain ⟨a, b⟩ := hp t j
          unfold loss
          split_ifs with hr
          · rw [abs_of_nonpos (by linarith)]; ring
          · rw [sub_zero, abs_of_nonneg a]; ring
        simp only [e]
        rw [← mul_sum, ← sum_div, sum_sub_distrib]
        unfold pred at h
        cases hr : r t
        · rw [hr] at h
          simp only [decide_eq_false_iff_not, not_not] at h
          simp only [Bool.false_eq_true, ite_false]; linarith
        · rw [hr] at h
          simp only [decide_eq_true_eq, not_le] at h
          simp only [ite_true]; linarith
      have h1 : ∑ j, wt f p r (t+1) j ≤ (∑ j, wt f p r t j) * (1 - η * k) := by
        have : η * (∑ j, wt f p r t j * (k + m * (loss (p t j) (r t) - 1/2)))
            ≤ η * ∑ j, wt f p r t j * g (loss (p t j) (r t)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hη0.le
          obtain ⟨a, b⟩ := hloss t j
          exact mul_le_mul_of_nonneg_left (hline _ a b) (hpos t j).le
        have e1 : ∑ j, wt f p r t j * (k + m * (loss (p t j) (r t) - 1/2))
            = k * (∑ j, wt f p r t j)
              + m * ∑ j, wt f p r t j * (loss (p t j) (r t) - 1/2) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
        have e2 : ∑ j, wt f p r (t+1) j
            = (∑ j, wt f p r t j) - η * ∑ j, wt f p r t j * g (loss (p t j) (r t)) := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by rw [wt]; simp only [hf]; ring
        have h3 := mul_nonneg hη0.le (mul_nonneg hm hwrong)
        rw [e1] at this
        rw [e2]; nlinarith
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun j _ => (hpos t j).le))
      have := add_one_le_exp (-(η * k * 1))
      linarith
  have hpot : ∀ T, ∑ j, wt f p r T j ≤ n * exp (-(η * k * mistakes f p r T)) := by
    intro T
    induction T with
    | zero => simp [wt, mistakes]
    | succ T ih =>
      refine (hstep T).trans ?_
      refine (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_assoc, ← exp_add]
      congr 2
      unfold mistakes; rw [sum_range_succ]; ring
  have hexp : ∀ T, total p r T i * log (1 - η) ≤ log (wt f p r T i) := by
    intro T
    induction T with
    | zero => simp [total, wt]
    | succ T ih =>
      obtain ⟨a, b⟩ := hloss T i
      obtain ⟨c, d⟩ := hg _ a b
      rw [wt, log_mul (hpos T i).ne' (lt_of_lt_of_le (by norm_num) (hfac T i)).ne']
      unfold total at ih ⊢
      rw [sum_range_succ, add_mul]
      refine add_le_add ih ?_
      have h1 := neg_log_le η _ hη0 (by linarith) c (d.trans b)
      have h2 : log (1 - η) ≤ 0 := log_nonpos (by linarith) (by linarith)
      exact (mul_le_mul_of_nonpos_right d h2).trans h1
  have hn : (0:ℝ) < n := by exact_mod_cast (Fin.pos i)
  have h1 : wt f p r T i ≤ n * exp (-(η * k * mistakes f p r T)) :=
    (single_le_sum (fun j _ => (hpos T j).le) (mem_univ i)).trans (hpot T)
  have h2 := log_le_log (hpos T i) h1
  rw [log_mul hn.ne' (exp_pos _).ne', log_exp] at h2
  have h3 := (hexp T).trans h2
  have e : (-log (1 - η) / η) * total p r T i / k + log n / (η * k)
      = (-(total p r T i * log (1 - η)) + log n) / (η * k) := by
    field_simp
  rw [e, le_div_iff₀ (mul_pos hη0 hk)]
  linarith

/-- The paper's Theorem 12 constant, as a check of the setup. -/
theorem spherical_upper (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1/2)
    (p : ℕ → Fin n → ℝ) (r : ℕ → Bool) (hp : ∀ t j, 0 ≤ p t j ∧ p t j ≤ 1)
    (T : ℕ) (i : Fin n) :
    mistakes (fun q b => 1 - η * gsp (loss q b)) p r T
      ≤ (-log (1 - η) / η) * total p r T i / (1 - sqrt 2 / 2)
        + log n / (η * (1 - sqrt 2 / 2)) := by
  obtain ⟨_, h15⟩ := sqrt2_bounds
  exact upper_bound gsp _ (sqrt 2) (by linarith) (sqrt_nonneg _)
    (fun s a b => ⟨gsp_nonneg s b a, gsp_le s a b⟩) gsp_line η hη0 hη1 p r hp T i

/-! ### A strictly proper rule with a better constant -/

lemma strictMono_of_finset (F F' : ℝ → ℝ) (hF : Continuous F) (S : Finset ℝ) :
    ∀ x y, x < y → (∀ z, x < z → z < y → z ∉ S → HasDerivAt F (F' z) z ∧ 0 < F' z) →
      F x < F y := by
  induction S using Finset.induction with
  | empty =>
    intro x y hxy h
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope F F' hxy hF.continuousOn
      (fun z hz => (h z hz.1 hz.2 (by simp)).1)
    have := (h c hc.1 hc.2 (by simp)).2
    rw [e, div_pos_iff_of_pos_right (sub_pos.2 hxy)] at this
    linarith
  | insert c S _ ih =>
    intro x y hxy h
    by_cases hc : x < c ∧ c < y
    · refine (ih x c hc.1 fun z h1 h2 h3 => ?_).trans (ih c y hc.2 fun z h1 h2 h3 => ?_)
      · exact h z h1 (h2.trans hc.2) (by simp [h2.ne, h3])
      · exact h z (hc.1.trans h1) h2 (by simp [h1.ne', h3])
    · refine ih x y hxy fun z h1 h2 h3 => h z h1 h2 ?_
      rw [mem_insert]
      rintro (rfl | h4)
      exacts [hc ⟨h1, h2⟩, h3 h4]

lemma log_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 37/100) :
    -(∑ i ∈ range 14, x ^ (i+1) / (i+1)) - 1/1000000 ≤ log (1 - x) ∧
    log (1 - x) ≤ -(∑ i ∈ range 14, x ^ (i+1) / (i+1)) + 1/1000000 := by
  have h := abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg h0]; linarith) 14
  rw [abs_of_nonneg h0] at h
  have e : x ^ (14+1) / (1 - x) ≤ 1/1000000 := by
    rw [div_le_iff₀ (by linarith)]
    have := pow_le_pow_left₀ h0 h1 (14+1)
    norm_num at this ⊢; linarith
  obtain ⟨a, b⟩ := abs_le.1 (h.trans e)
  constructor <;> linarith

noncomputable def mA (a : ℝ) : ℝ := (1 + log (1 - a)) / (-log (2 * a))
noncomputable def GA (a : ℝ) : ℝ := -log (1 - a) - a

/-- The slope is determined by requiring the tangent line to pass through `(1,1)`. -/
lemma exists_param : ∃ a m : ℝ, 3194/10000 ≤ a ∧ a ≤ 3196/10000 ∧
    1 ≤ m ∧ m ≤ 1375/1000 ∧ m * log (2 * a) = -(1 + log (1 - a)) ∧
    GA a + m * (1 - a) = 1 := by
  set H : ℝ → ℝ := fun a => GA a + mA a * (1 - a) - 1 with hH
  have hneg : ∀ a ∈ Set.Icc (3194/10000 : ℝ) (3196/10000), log (2*a) < 0 := fun a ha =>
    log_neg (by linarith [ha.1]) (by linarith [ha.2])
  have hc : ContinuousOn H (Set.Icc (3194/10000) (3196/10000)) := by
    have h1 : ContinuousOn (fun a : ℝ => log (1 - a)) (Set.Icc (3194/10000) (3196/10000)) :=
      (continuousOn_const.sub continuousOn_id).log fun a ha =>
        ne_of_gt (show (0:ℝ) < 1 - a by linarith [ha.2])
    have h2 : ContinuousOn (fun a : ℝ => log (2 * a)) (Set.Icc (3194/10000) (3196/10000)) :=
      (continuousOn_const.mul continuousOn_id).log fun a ha =>
        ne_of_gt (show (0:ℝ) < 2 * a by linarith [ha.1])
    have h3 : ContinuousOn mA (Set.Icc (3194/10000) (3196/10000)) :=
      (continuousOn_const.add h1).div h2.neg fun a ha => (neg_pos.2 (hneg a ha)).ne'
    exact ((h1.neg.sub continuousOn_id).add
      (h3.mul (continuousOn_const.sub continuousOn_id))).sub continuousOn_const
  -- numerical bounds
  have l1 := log_bounds (3194/10000) (by norm_num) (by norm_num)
  have l2 := log_bounds (3196/10000) (by norm_num) (by norm_num)
  have l3 := log_bounds (3612/10000) (by norm_num) (by norm_num)
  have l4 := log_bounds (3608/10000) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at l1 l2 l3 l4
  have e1 : (1:ℝ) - 3194/10000 = 3403/5000 := by norm_num
  have e2 : (1:ℝ) - 3196/10000 = 1701/2500 := by norm_num
  have e3 : (2:ℝ) * (3194/10000) = 1597/2500 := by norm_num
  have e4 : (2:ℝ) * (3196/10000) = 799/1250 := by norm_num
  have H1 : H (3194/10000) ≤ 0 := by
    have hm : mA (3194/10000) ≤ 13729/10000 := by
      unfold mA; rw [e1, e3, div_le_iff₀ (by linarith [l3.2])]; linarith [l1.2, l3.2]
    simp only [hH, GA]; rw [e1]; linarith [l1.1]
  have H2 : 0 ≤ H (3196/10000) := by
    have hm : 1374/1000 ≤ mA (3196/10000) := by
      unfold mA; rw [e2, e4, le_div_iff₀ (by linarith [l4.2])]; linarith [l2.1, l4.1]
    simp only [hH, GA]; rw [e2]; linarith [l2.2]
  obtain ⟨a, ha, h0⟩ := intermediate_value_Icc (by norm_num) hc ⟨H1, H2⟩
  have hl := hneg a ha
  have m1 : log (1 - a) ≤ log (3403/5000) := log_le_log (by linarith [ha.2]) (by linarith [ha.1])
  have m2 : log (1701/2500) ≤ log (1 - a) := log_le_log (by norm_num) (by linarith [ha.2])
  have m3 : log (2*a) ≤ log (799/1250) := log_le_log (by linarith [ha.1]) (by linarith [ha.2])
  have m4 : log (1597/2500) ≤ log (2*a) := log_le_log (by norm_num) (by linarith [ha.1])
  refine ⟨a, mA a, ha.1, ha.2, ?_, ?_, ?_, ?_⟩
  · unfold mA; rw [le_div_iff₀ (neg_pos.2 hl)]; linarith [m2, m4, l2.1, l3.1]
  · unfold mA; rw [div_le_iff₀ (neg_pos.2 hl)]; linarith [m1, m3, l1.2, l4.2]
  · unfold mA
    rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.2 hl.ne)]; ring
  · simp only [hH] at h0; linarith

/-- The penalty of the better rule; `k = GA a + m (1/2 - a)`. -/
noncomputable def gst (a m s : ℝ) : ℝ :=
  if s ≤ a then -log (1 - s) - s
  else if s ≤ 1/2 then GA a + m * (s - a)
  else if s ≤ 1 - a then GA a + m * (1/2 - a) + m * (-log (2 * (1 - s)) + 1/2 - s)
  else s

section
variable {a m : ℝ} (ha : 3194/10000 ≤ a) (ha' : a ≤ 3196/10000) (hm : 1 ≤ m)
  (hm' : m ≤ 1375/1000) (hL : m * log (2 * a) = -(1 + log (1 - a)))
  (h1 : GA a + m * (1 - a) = 1)
include ha ha'

lemma val_end (hL : m * log (2 * a) = -(1 + log (1 - a))) :
    GA a + m * (1/2 - a) + m * (-log (2 * a) + 1/2 - (1 - a)) = 1 - a := by
  unfold GA; nlinarith

lemma gst_cont (hL : m * log (2 * a) = -(1 + log (1 - a))) : Continuous (gst a m) := by
  have c1 : ContinuousOn (fun s : ℝ => -log (1 - s) - s) (Set.Iic a) :=
    (((continuousOn_const.sub continuousOn_id).log fun s hs =>
      ne_of_gt (show (0:ℝ) < 1 - s by linarith [Set.mem_Iic.1 hs])).neg).sub continuousOn_id
  have c3 : ContinuousOn (fun s : ℝ => GA a + m * (1/2 - a) + m * (-log (2 * (1 - s)) + 1/2 - s))
      (Set.Iic (1 - a)) :=
    continuousOn_const.add (continuousOn_const.mul
      (((((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).log fun s hs =>
        ne_of_gt (show (0:ℝ) < 2 * (1 - s) by linarith [Set.mem_Iic.1 hs])).neg).add
        continuousOn_const).sub
        continuousOn_id))
  have e1 : Continuous fun s : ℝ => if s ≤ 1 - a then
      GA a + m * (1/2 - a) + m * (-log (2 * (1 - s)) + 1/2 - s) else s := by
    refine continuous_if_le continuous_id continuous_const c3 continuousOn_id fun s hs => ?_
    subst hs
    have : 2 * (1 - (1 - a)) = 2 * a := by ring
    rw [this]; exact val_end ha ha' hL
  have e2 : Continuous fun s : ℝ => if s ≤ 1/2 then GA a + m * (s - a) else
      if s ≤ 1 - a then
        GA a + m * (1/2 - a) + m * (-log (2 * (1 - s)) + 1/2 - s) else s := by
    refine continuous_if_le continuous_id continuous_const (by fun_prop) e1.continuousOn
      fun s hs => ?_
    subst hs
    rw [if_pos (by linarith)]
    norm_num
  refine continuous_if_le continuous_id continuous_const c1 e2.continuousOn fun s hs => ?_
  subst hs
  rw [if_pos (by linarith)]
  unfold GA; ring

lemma GA_bounds : 0 ≤ GA a ∧ GA a ≤ a := by
  have p : (0:ℝ) < 1 - a := by linarith
  have u := log_le_sub_one_of_pos p
  have l := one_sub_inv_le_log_of_pos p
  have e : 1 - (1 - a)⁻¹ = -(a / (1 - a)) := by field_simp; ring
  have : a / (1 - a) ≤ 2 * a := by rw [div_le_iff₀ p]; nlinarith
  unfold GA; constructor <;> linarith

include hm hm' hL h1

/-- `0 ≤ g s ≤ s` and `g` lies above the line. -/
lemma gst_props (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 ≤ gst a m s ∧ gst a m s ≤ s ∧
      GA a + m * (1/2 - a) + m * (s - 1/2) ≤ gst a m s := by
  obtain ⟨G0, G1⟩ := GA_bounds ha ha'
  have hk : GA a + m * (1/2 - a) = 1 - m/2 := by linarith
  unfold gst
  split_ifs with c1 c2 c3
  · have p : (0:ℝ) < 1 - s := by linarith
    have u := log_le_sub_one_of_pos p
    have l := one_sub_inv_le_log_of_pos p
    have e : 1 - (1 - s)⁻¹ = -(s / (1 - s)) := by field_simp; ring
    have : s / (1 - s) ≤ 2 * s := by rw [div_le_iff₀ p]; nlinarith
    refine ⟨by linarith, by linarith, ?_⟩
    -- left of `a`: convexity
    have q : (0:ℝ) < 1 - a := by linarith
    have v := one_sub_inv_le_log_of_pos (div_pos q p)
    rw [log_div q.ne' p.ne', inv_div] at v
    have w : -(a - s) / (1 - a) ≤ log (1 - a) - log (1 - s) := by
      refine le_trans (le_of_eq ?_) v
      field_simp; ring
    have : (a - s) / (1 - a) ≤ (a - s) * (3/2) := by
      rw [div_le_iff₀ q]; nlinarith
    rw [neg_div] at w
    unfold GA
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 c1)]
  · push Not at c1
    refine ⟨by nlinarith, ?_, by linarith⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 c2)]
  · push Not at c1 c2
    set x := 1 - s with hx
    have hx0 : (0:ℝ) < x := by linarith
    have hxa : a ≤ x := by linarith
    have hx2 : x < 1/2 := by linarith
    have l2 := one_sub_inv_le_log_of_pos (inv_pos.2 (show (0:ℝ) < 2 * x by linarith))
    rw [log_inv, inv_inv] at l2
    have low : s - 1/2 ≤ -log (2 * x) + 1/2 - s := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left low (show 0 ≤ m by linarith)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ m by linarith) (show 0 ≤ s - 1/2 by linarith)]
    · have v := one_sub_inv_le_log_of_pos (div_pos hx0 (show (0:ℝ) < a by linarith))
      rw [log_div hx0.ne' (by linarith : a ≠ 0), inv_div] at v
      have e : log (2 * x) - log (2 * a) = log x - log a := by
        rw [log_mul two_ne_zero hx0.ne', log_mul two_ne_zero (by linarith : a ≠ 0)]; ring
      have v' : (x - a) / x ≤ log x - log a := by
        refine le_trans (le_of_eq ?_) v
        field_simp
      have key : (x - a) ≤ m * ((x - a) / x - (x - a)) := by
        have hd : 2 * (x - a) ≤ (x - a) / x := by
          rw [le_div_iff₀ hx0]; nlinarith
        have h0 : 0 ≤ (x - a) / x - (x - a) := by linarith
        have := mul_le_mul_of_nonneg_right hm h0
        linarith
      have := mul_le_mul_of_nonneg_left v' (show 0 ≤ m by linarith)
      have hend := val_end ha ha' hL
      have hs : s = 1 - x := by rw [hx]; ring
      nlinarith
    · have := mul_le_mul_of_nonneg_left low (show 0 ≤ m by linarith)
      linarith
  · push Not at c1 c2 c3
    refine ⟨s0, le_rfl, ?_⟩
    rw [hk]; nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 s1)]

omit h1 hm'

/-- Strict properness: reporting the true belief `b` uniquely minimizes the expected penalty. -/
lemma gst_proper (b p : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (p0 : 0 ≤ p) (p1 : p ≤ 1) (hne : p ≠ b) :
    b * gst a m (1 - b) + (1 - b) * gst a m b
      < b * gst a m (1 - p) + (1 - b) * gst a m p := by
  set F : ℝ → ℝ := fun p => b * gst a m (1 - p) + (1 - b) * gst a m p with hF
  set w : ℝ → ℝ := fun t => if t < a then 1 / (1 - t) else if t < 1/2 then m / t
    else if t < 1 - a then m / (1 - t) else 1 / t with hw
  have cg := gst_cont ha ha' hL
  have cF : Continuous F :=
    (continuous_const.mul (cg.comp (continuous_const.sub continuous_id))).add
      (continuous_const.mul cg)
  set S : Finset ℝ := {a, 1/2, 1 - a} with hS
  -- derivative of the penalty away from the three break points
  have dg : ∀ t, 0 < t → t < 1 → t ∉ S → HasDerivAt (gst a m) (t * w t) t := by
    intro t t0 t1 tS
    simp only [hS, mem_insert, mem_singleton, not_or] at tS
    obtain ⟨n1, n2, n3⟩ := tS
    rcases lt_or_gt_of_ne n1 with c1 | c1
    · have e : gst a m =ᶠ[nhds t] fun s => -log (1 - s) - s := by
        filter_upwards [Iio_mem_nhds c1] with s hs
        simp only [gst, if_pos (le_of_lt (show s < a from hs))]
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      have d := ((((hasDerivAt_id t).const_sub 1).log (by
        simp only [id]; intro h; linarith)).neg).sub (hasDerivAt_id t)
      refine d.congr_deriv ?_
      have : 1 - t ≠ 0 := by intro h; linarith
      simp only [hw, if_pos c1, id]; field_simp; ring
    rcases lt_or_gt_of_ne n2 with c2 | c2
    · have e : gst a m =ᶠ[nhds t] fun s => GA a + m * (s - a) := by
        filter_upwards [Ioo_mem_nhds c1 c2] with s hs
        simp only [gst, if_neg (not_le.2 hs.1), if_pos (le_of_lt hs.2)]
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      have d := (((hasDerivAt_id t).sub_const a).const_mul m).const_add (GA a)
      refine d.congr_deriv ?_
      simp only [hw, if_neg (not_lt.2 c1.le), if_pos c2]; field_simp
    rcases lt_or_gt_of_ne n3 with c3 | c3
    · have e : gst a m =ᶠ[nhds t] fun s =>
          GA a + m * (1/2 - a) + m * (-log (2 * (1 - s)) + 1/2 - s) := by
        filter_upwards [Ioo_mem_nhds c2 c3] with s hs
        have : ¬ s ≤ a := by have := hs.1; intro h; linarith
        simp only [gst, if_neg this, if_neg (not_le.2 hs.1), if_pos (le_of_lt hs.2)]
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      have d := (((((((hasDerivAt_id t).const_sub 1).const_mul 2).log (by
        simp only [id]; intro h; linarith)).neg).add_const (1/2)).sub
        (hasDerivAt_id t)).const_mul m |>.const_add (GA a + m * (1/2 - a))
      refine d.congr_deriv ?_
      have : 1 - t ≠ 0 := by intro h; linarith
      simp only [hw, if_neg (not_lt.2 c1.le), if_neg (not_lt.2 c2.le), if_pos c3, id]
      field_simp; ring
    · have e : gst a m =ᶠ[nhds t] fun s => s := by
        filter_upwards [Ioi_mem_nhds c3] with s hs
        have hs' : 1 - a < s := hs
        have q1 : ¬ s ≤ a := by intro h; linarith
        have q2 : ¬ s ≤ 1/2 := by intro h; linarith
        simp only [gst, if_neg q1, if_neg q2, if_neg (not_le.2 hs')]
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      refine (hasDerivAt_id t).congr_deriv ?_
      have q1 : ¬ t < a := by intro h; linarith
      have q2 : ¬ t < 1/2 := by intro h; linarith
      simp only [hw, if_neg q1, if_neg q2, if_neg (not_lt.2 c3.le)]
      field_simp
  have mem1 : ∀ t : ℝ, t ∉ S → 1 - t ∉ S := by
    intro t tS
    simp only [hS, mem_insert, mem_singleton, not_or] at tS ⊢
    obtain ⟨n1, n2, n3⟩ := tS
    exact ⟨fun h => n3 (by linarith), fun h => n2 (by linarith), fun h => n1 (by linarith)⟩
  have wsym : ∀ t : ℝ, t ∉ S → w (1 - t) = w t := by
    intro t tS
    simp only [hS, mem_insert, mem_singleton, not_or] at tS
    obtain ⟨n1, n2, n3⟩ := tS
    have r : 1 - (1 - t) = t := by ring
    rcases lt_or_gt_of_ne n1 with c1 | c1
    · have q1 : ¬ 1 - t < a := by intro h; linarith
      have q2 : ¬ 1 - t < 1/2 := by intro h; linarith
      have q3 : ¬ 1 - t < 1 - a := by intro h; linarith
      simp only [hw, if_pos c1, if_neg q1, if_neg q2, if_neg q3]
    rcases lt_or_gt_of_ne n2 with c2 | c2
    · have q1 : ¬ 1 - t < a := by intro h; linarith
      have q2 : ¬ 1 - t < 1/2 := by intro h; linarith
      have q3 : 1 - t < 1 - a := by linarith
      simp only [hw, if_neg (not_lt.2 c1.le), if_pos c2, if_neg q1, if_neg q2, if_pos q3, r]
    rcases lt_or_gt_of_ne n3 with c3 | c3
    · have q1 : ¬ 1 - t < a := by intro h; linarith
      have q2 : 1 - t < 1/2 := by linarith
      simp only [hw, if_neg (not_lt.2 c1.le), if_neg (not_lt.2 c2.le), if_pos c3, if_neg q1,
        if_pos q2]
    · have q1 : 1 - t < a := by linarith
      have q2 : ¬ t < 1/2 := by intro h; linarith
      simp only [hw, if_neg (not_lt.2 c1.le), if_neg q2, if_neg (not_lt.2 c3.le), if_pos q1, r]
  have wpos : ∀ t : ℝ, 0 < t → t < 1 → 0 < w t := by
    intro t t0 t1
    have : 0 < 1 - t := by linarith
    have : 0 < m := by linarith
    simp only [hw]; split_ifs <;> positivity
  have dF : ∀ t, 0 < t → t < 1 → t ∉ S → HasDerivAt F (w t * (t - b)) t := by
    intro t t0 t1 tS
    have d1 := (dg (1 - t) (by linarith) (by linarith) (mem1 t tS)).comp t
      ((hasDerivAt_id t).const_sub 1)
    have d := (d1.const_mul b).add ((dg t t0 t1 tS).const_mul (1 - b))
    refine d.congr_deriv ?_
    rw [wsym t tS]; ring
  show F b < F p
  rcases lt_or_gt_of_ne hne with h | h
  · have := strictMono_of_finset (fun t => -F t) (fun t => -(w t * (t - b))) cF.neg S p b h
      (fun z z0 z1 zS => ⟨(dF z (by linarith) (by linarith) zS).neg, by
        have := mul_pos (wpos z (by linarith) (by linarith)) (show 0 < b - z by linarith)
        nlinarith⟩)
    linarith
  · exact strictMono_of_finset F (fun t => w t * (t - b)) cF S b p h
      (fun z z0 z1 zS => ⟨dF z (by linarith) (by linarith) zS,
        mul_pos (wpos z (by linarith) (by linarith)) (by linarith)⟩)

end

/-- **A better incentive-compatible weighted majority.** There is a symmetric, strictly proper
penalty `g` with values in `[0,1]` whose deterministic weighted majority has loss factor
below `16/5`, which is less than the paper's `2 + √2`. -/
theorem better_rule : ∃ g : ℝ → ℝ,
    (∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ g s ∧ g s ≤ s) ∧ g 0 = 0 ∧ g 1 = 1 ∧
    (∀ b p, 0 ≤ b → b ≤ 1 → 0 ≤ p → p ≤ 1 → p ≠ b →
      b * g (1 - b) + (1 - b) * g b < b * g (1 - p) + (1 - b) * g p) ∧
    ∃ k : ℝ, 5/16 ≤ k ∧ (16:ℝ)/5 < 2 + sqrt 2 ∧
      ∀ (η : ℝ), 0 < η → η < 1/2 → ∀ (n : ℕ) (p : ℕ → Fin n → ℝ) (r : ℕ → Bool),
        (∀ t j, 0 ≤ p t j ∧ p t j ≤ 1) → ∀ (T : ℕ) (i : Fin n),
        mistakes (fun q b => 1 - η * g (loss q b)) p r T
          ≤ (-log (1 - η) / η) * total p r T i / k + log n / (η * k) := by
  obtain ⟨a, m, ha, ha', hm, hm', hL, h1⟩ := exists_param
  have props := gst_props ha ha' hm hm' hL h1
  have hk : GA a + m * (1/2 - a) = 1 - m/2 := by linarith
  refine ⟨gst a m, fun s s0 s1 => ⟨(props s s0 s1).1, (props s s0 s1).2.1⟩, ?_, ?_,
    gst_proper ha ha' hm hL, 1 - m/2, by linarith, ?_, ?_⟩
  · have : (0:ℝ) ≤ a := by linarith
    simp [gst, this]
  · have q1 : ¬ (1:ℝ) ≤ a := by intro h; linarith
    have q2 : ¬ (1:ℝ) ≤ 1 - a := by intro h; linarith
    simp only [gst, if_neg q1, if_neg q2, if_neg (show ¬ (1:ℝ) ≤ 1/2 by norm_num)]
  · have := sqrt2_bounds.1
    norm_num at this ⊢; linarith
  · intro η hη0 hη1 n p r hp T i
    refine upper_bound (gst a m) (1 - m/2) m (by linarith) (by linarith)
      (fun s s0 s1 => ⟨(props s s0 s1).1, (props s s0 s1).2.1⟩)
      (fun s s0 s1 => ?_) η hη0 hη1 p r hp T i
    rw [← hk]; exact (props s s0 s1).2.2

end SelfishExperts

#print axioms SelfishExperts.spherical_lower
#print axioms SelfishExperts.spherical_upper
#print axioms SelfishExperts.better_rule
