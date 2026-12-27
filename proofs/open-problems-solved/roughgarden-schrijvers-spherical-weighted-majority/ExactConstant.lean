import Mathlib

/-!
Roughgarden & Schrijvers, "Online Prediction with Selfish Experts" (arXiv 1702.03615).
Deterministic weighted majority with multiplicative updates `1 - η g(loss)`.

New here: `lower_general` and `exact_constant`. For symmetric proper penalties `g` with
`g 0 = 0`, `g 1 = 1` the best constant is exactly `1/(1 - m/2)` (about 3.19), where `(a, m)`
solve the two displayed equations. Ties in the vote go to outcome `true` and the adversary's
outcomes are all `false`.
Earlier results kept in the file: `spherical_lower`, `spherical_upper`, `better_rule`.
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


/-! ### The matching lower bound: no symmetric proper rule does better -/

/-- Symmetric properness of the penalty `g` (penalty as a function of the absolute loss):
a truthful report minimises the expected penalty. -/
def Proper (g : ℝ → ℝ) : Prop :=
  ∀ b p, 0 ≤ b → b ≤ 1 → 0 ≤ p → p ≤ 1 →
    b * g (1 - b) + (1 - b) * g b ≤ b * g (1 - p) + (1 - b) * g p

section
variable {g : ℝ → ℝ} (hg : Proper g)
include hg

lemma proper_incr (x y : ℝ) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
    x * (g (1-x) - g (1-y)) ≤ (1-x) * (g y - g x) ∧
    (1-y) * (g y - g x) ≤ y * (g (1-x) - g (1-y)) := by
  have h1 := hg x y x0 (by linarith) (by linarith) y1
  have h2 := hg y x (by linarith) y1 x0 (by linarith)
  constructor <;> nlinarith

lemma proper_mono (x y : ℝ) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) : g x ≤ g y := by
  rcases eq_or_lt_of_le xy with h | h
  · rw [h]
  obtain ⟨u, v⟩ := proper_incr hg x y x0 xy y1
  have a := mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ y by linarith)
  have b := mul_le_mul_of_nonneg_left v x0
  have : 0 ≤ (y - x) * (g y - g x) := by nlinarith
  have := nonneg_of_mul_nonneg_right this (by linarith : (0:ℝ) < y - x)
  linarith
end

/-- Log-weight lost in one round at loss `s`. -/
noncomputable def Phi (g : ℝ → ℝ) (η s : ℝ) : ℝ := -log (1 - η * g s)

/-- Increment comparison on two mirrored intervals. -/
lemma pair_ineq {g : ℝ → ℝ} (hg : Proper g) (g0 : g 0 = 0) (g1 : g 1 = 1)
    (η : ℝ) (η0 : 0 < η) (η1 : η < 1) (x z d1 d2 : ℝ) (x0 : 0 ≤ x) (xz : x ≤ z)
    (z0 : 0 < z) (z2 : z ≤ 1/2) (h1 : d1 ≤ 0) (h2 : 0 ≤ d2) (h : 0 ≤ z * d1 + (1-z) * d2) :
    0 ≤ (Phi g η z - Phi g η x) * d1 + (Phi g η (1-x) - Phi g η (1-z)) * d2 := by
  have mono := proper_mono hg
  have le1 : ∀ s, 0 ≤ s → s ≤ 1 → g s ≤ 1 := fun s a b => g1 ▸ mono s 1 a b le_rfl
  have pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < 1 - η * g s := fun s a b => by
    nlinarith [le1 s a b]
  set c := g (1/2) with hc
  have c1 : c ≤ 1 := le1 _ (by norm_num) (by norm_num)
  have cpos : 0 < 1 - η * c := pos _ (by norm_num) (by norm_num)
  set l := η / (1 - η * c) with hl
  have l0 : 0 ≤ l := div_nonneg η0.le cpos.le
  -- below the midpoint
  have gx : g x ≤ g z := mono x z x0 xz (by linarith)
  have gz : g z ≤ c := mono z (1/2) z0.le z2 (by norm_num)
  have A : Phi g η z - Phi g η x ≤ l * (g z - g x) := by
    have p1 := pos x x0 (by linarith)
    have p2 := pos z z0.le (by linarith)
    have e : Phi g η z - Phi g η x = log ((1 - η * g x) / (1 - η * g z)) := by
      rw [log_div p1.ne' p2.ne']; unfold Phi; ring
    have q := log_le_sub_one_of_pos (div_pos p1 p2)
    have e2 : (1 - η * g x) / (1 - η * g z) - 1 = η * (g z - g x) / (1 - η * g z) := by
      rw [div_sub_one p2.ne']; ring_nf
    have : η * (g z - g x) / (1 - η * g z) ≤ η * (g z - g x) / (1 - η * c) :=
      div_le_div_of_nonneg_left (mul_nonneg η0.le (by linarith)) cpos
        (by nlinarith)
    have e3 : l * (g z - g x) = η * (g z - g x) / (1 - η * c) := by rw [hl]; ring
    rw [e, e3]; linarith
  -- above the midpoint
  have gm : g (1-z) ≤ g (1-x) := mono _ _ (by linarith) (by linarith) (by linarith)
  have gc : c ≤ g (1-z) := mono _ _ (by norm_num) (by linarith) (by linarith)
  have B : l * (g (1-x) - g (1-z)) ≤ Phi g η (1-x) - Phi g η (1-z) := by
    have p1 := pos (1-z) (by linarith) (by linarith)
    have p2 := pos (1-x) (by linarith) (by linarith)
    have e : Phi g η (1-x) - Phi g η (1-z) = -log ((1 - η * g (1-x)) / (1 - η * g (1-z))) := by
      rw [log_div p2.ne' p1.ne']; unfold Phi; ring
    have q := log_le_sub_one_of_pos (div_pos p2 p1)
    have e2 : (1 - η * g (1-x)) / (1 - η * g (1-z)) - 1
        = -(η * (g (1-x) - g (1-z)) / (1 - η * g (1-z))) := by
      rw [div_sub_one p1.ne']; ring
    have : η * (g (1-x) - g (1-z)) / (1 - η * c) ≤ η * (g (1-x) - g (1-z)) / (1 - η * g (1-z)) :=
      div_le_div_of_nonneg_left (mul_nonneg η0.le (by linarith)) p1
        (by nlinarith)
    have e3 : l * (g (1-x) - g (1-z)) = η * (g (1-x) - g (1-z)) / (1 - η * c) := by rw [hl]; ring
    rw [e, e3]; linarith
  have mir := (proper_incr hg x z x0 xz (by linarith)).2
  set D := g z - g x
  set E := g (1-x) - g (1-z)
  have D0 : 0 ≤ D := by simp only [D]; linarith
  have key : 0 ≤ z * (D * d1 + E * d2) := by
    have k1 : 0 ≤ D * (z * d1 + (1-z) * d2) := mul_nonneg D0 h
    have k2 : (1-z) * D * d2 ≤ z * E * d2 := mul_le_mul_of_nonneg_right mir h2
    nlinarith
  have key' : 0 ≤ D * d1 + E * d2 := nonneg_of_mul_nonneg_right key z0
  have a1 : l * D * d1 ≤ (Phi g η z - Phi g η x) * d1 := mul_le_mul_of_nonpos_right A h1
  have a2 : l * E * d2 ≤ (Phi g η (1-x) - Phi g η (1-z)) * d2 := mul_le_mul_of_nonneg_right B h2
  have := mul_nonneg l0 key'
  nlinarith

/-- A decreasing sequence has its initial averages above the total average. -/
lemma front (a : ℕ → ℝ) (N s : ℕ) (hs : s ≤ N) (ha : ∀ i j, i ≤ j → j < N → a j ≤ a i)
    (h0 : ∀ i < N, 0 ≤ a i) :
    (s:ℝ) * ∑ i ∈ range N, a i ≤ N * ∑ i ∈ range s, a i := by
  rcases eq_or_lt_of_le hs with h | h
  · rw [h]
  have u : (s:ℝ) * a s ≤ ∑ i ∈ range s, a i := by
    have := card_nsmul_le_sum (range s) a (a s) (fun i hi => ha i s (mem_range.1 hi).le h)
    simpa using this
  have v : ∑ i ∈ Ico s N, a i ≤ ((N:ℝ) - s) * a s := by
    have := sum_le_card_nsmul (Ico s N) a (a s) (fun i hi => by
      obtain ⟨p, q⟩ := mem_Ico.1 hi; exact ha s i p q)
    simpa [Nat.cast_sub hs] using this
  rw [← sum_range_add_sum_Ico a hs]
  have sN : (s:ℝ) ≤ N := by exact_mod_cast hs
  nlinarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ N - s by linarith)]

lemma periodic (a : ℕ → ℝ) (N t : ℕ) (hN : 0 < N) (ha : ∀ i j, i ≤ j → j < N → a j ≤ a i)
    (h0 : ∀ i < N, 0 ≤ a i) :
    (t:ℝ) * ∑ i ∈ range N, a i ≤ N * ∑ τ ∈ range t, a (τ % N) := by
  have full : ∀ q s, s ≤ N → ∑ τ ∈ range (q * N + s), a (τ % N)
      = q * ∑ i ∈ range N, a i + ∑ i ∈ range s, a i := by
    have part : ∀ q s, s ≤ N → ∑ i ∈ range s, a ((q * N + i) % N) = ∑ i ∈ range s, a i := by
      intro q s hs
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.1 hi) hs)]
    have whole : ∀ q, ∑ τ ∈ range (q * N), a (τ % N) = q * ∑ i ∈ range N, a i := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, sum_range_add, ih, part q N le_rfl]; push_cast; ring
    intro q s hs
    rw [sum_range_add, whole, part q s hs]
  have hs : t % N ≤ N := (Nat.mod_lt _ hN).le
  have et : t / N * N + t % N = t := Nat.div_add_mod' t N
  have := full (t / N) (t % N) hs
  rw [et] at this
  rw [this]
  have f := front a N (t % N) hs ha h0
  have c : (t:ℝ) = (t / N : ℕ) * (N:ℝ) + (t % N : ℕ) := by exact_mod_cast et.symm
  rw [c]; nlinarith

/-- The adversary. `N` experts report the values `X` (increasing), the heavier the expert the
larger the value; one further expert runs through `Y` (decreasing) periodically; the outcome is
always `false`. -/
lemma game {g : ℝ → ℝ} (η : ℝ) (η0 : 0 < η) (η1 : η < 1) (N : ℕ) (N0 : 0 < N)
    (X Y : ℕ → ℝ) (δ : ℝ)
    (hX : ∀ i < N, 0 ≤ X i ∧ X i ≤ 1) (hY : ∀ i < N, 0 ≤ Y i ∧ Y i ≤ 1)
    (gX : ∀ i < N, 0 ≤ g (X i) ∧ g (X i) ≤ 1) (gY : ∀ i < N, 0 ≤ g (Y i) ∧ g (Y i) ≤ 1)
    (Xanti : ∀ i j, i ≤ j → j < N → X j ≤ X i) (Yanti : ∀ i j, i ≤ j → j < N → Y j ≤ Y i)
    (gXm : ∀ i < N, ∀ j < N, X i ≤ X j → g (X i) ≤ g (X j))
    (gYanti : ∀ i j, i ≤ j → j < N → g (Y j) ≤ g (Y i))
    (hmean : (1/2 + δ) * N ≤ ∑ i ∈ range N, X i) (hN : 1 ≤ 2 * δ * N * (1 - η))
    (hPhi : ∑ i ∈ range N, Phi g η (X i) ≤ ∑ i ∈ range N, Phi g η (Y i)) (K : ℕ) :
    ∃ (n : ℕ) (p : ℕ → Fin n → ℝ) (i : Fin n), (∀ t j, 0 ≤ p t j ∧ p t j ≤ 1) ∧
      mistakes (fun q b => 1 - η * g (loss q b)) p (fun _ => false) (K * N) = (K * N : ℕ) ∧
      total p (fun _ => false) (K * N) i = K * ∑ i ∈ range N, Y i := by
  -- increasing version of `X`
  set Z : Fin N → ℝ := fun j => X (Fin.rev j) with hZ
  have Zmono : Monotone Z := fun a b hab =>
    Xanti _ _ (by exact_mod_cast Fin.rev_le_rev.2 hab) (Fin.rev a).2
  have Zsum : ∀ F : ℝ → ℝ, ∑ j, F (Z j) = ∑ i ∈ range N, F (X i) := by
    intro F
    rw [← Fin.sum_univ_eq_sum_range (fun i => F (X i)) N]
    exact Equiv.sum_comp Fin.revPerm (fun j : Fin N => F (X j))
  have Zb : ∀ j, 0 ≤ Z j ∧ Z j ≤ 1 := fun j => hX _ (Fin.rev j).2
  have gZb : ∀ j, 0 ≤ g (Z j) ∧ g (Z j) ≤ 1 := fun j => gX _ (Fin.rev j).2
  have gZm : ∀ a b : Fin N, a ≤ b → g (Z a) ≤ g (Z b) := fun a b hab =>
    gXm _ (Fin.rev a).2 _ (Fin.rev b).2 (Zmono hab)
  -- the report of expert `j` at bulk weights `w`
  set rp : (Fin N → ℝ) → Fin N → ℝ := fun w j => Z ((Tuple.sort w).symm j) with hrp
  let bw : ℕ → Fin N → ℝ := fun t => Nat.rec (fun _ => (1:ℝ))
    (fun _ w j => w j * (1 - η * g (rp w j))) t
  have bw0 : ∀ j, bw 0 j = 1 := fun _ => rfl
  have bws : ∀ t j, bw (t+1) j = bw t j * (1 - η * g (rp (bw t) j)) := fun _ _ => rfl
  have fac : ∀ s, 0 ≤ g s → g s ≤ 1 → 1 - η ≤ 1 - η * g s ∧ 1 - η * g s ≤ 1 := by
    intro s a b
    constructor <;> nlinarith [mul_nonneg η0.le a, mul_le_mul_of_nonneg_left b η0.le]
  have rfac : ∀ w j, 1 - η ≤ 1 - η * g (rp w j) ∧ 1 - η * g (rp w j) ≤ 1 := fun w j =>
    fac _ (gZb _).1 (gZb _).2
  have bwpos : ∀ t j, 0 < bw t j := by
    intro t
    induction t with
    | zero => intro j; rw [bw0]; norm_num
    | succ t ih =>
      intro j; rw [bws]
      exact mul_pos (ih j) (lt_of_lt_of_le (by linarith) (rfac _ j).1)
  have bal : ∀ t i j, (1-η) * bw t i ≤ bw t j := by
    intro t
    induction t with
    | zero => intro i j; rw [bw0, bw0]; linarith
    | succ t ih =>
      intro i j
      rw [bws, bws]
      set w := bw t with hw
      set σ := Tuple.sort w with hσ
      have sm : Monotone (w ∘ σ) := Tuple.monotone_sort w
      have wi := (bwpos t i).le
      have wj := (bwpos t j).le
      rw [← hw] at wi wj
      have fi := rfac w i
      have fj := rfac w j
      rcases le_total (σ.symm i) (σ.symm j) with h | h
      · have hw' : w i ≤ w j := by simpa using sm h
        calc (1-η) * (w i * (1 - η * g (rp w i))) ≤ (1-η) * (w j * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hw' fi.2 (by linarith [fi.1]) wj) (by linarith)
          _ = w j * (1-η) := by ring
          _ ≤ w j * (1 - η * g (rp w j)) := mul_le_mul_of_nonneg_left fj.1 wj
      · have gm : g (rp w j) ≤ g (rp w i) := gZm _ _ h
        have f' : 1 - η * g (rp w i) ≤ 1 - η * g (rp w j) := by
          have := mul_le_mul_of_nonneg_left gm η0.le; linarith
        calc (1-η) * (w i * (1 - η * g (rp w i)))
            = ((1-η) * w i) * (1 - η * g (rp w i)) := by ring
          _ ≤ w j * (1 - η * g (rp w j)) :=
              mul_le_mul (ih i j) f' (by linarith [fi.1]) wj
  have PhiZ : ∀ w : Fin N → ℝ, ∑ j, Phi g η (rp w j) = ∑ i ∈ range N, Phi g η (X i) := by
    intro w
    rw [← Zsum]
    exact Equiv.sum_comp (Tuple.sort w).symm (fun j => Phi g η (Z j))
  have logsum : ∀ t, ∑ j, log (bw t j) = -(t * ∑ i ∈ range N, Phi g η (X i)) := by
    intro t
    induction t with
    | zero => simp [bw0]
    | succ t ih =>
      have : ∀ j, log (bw (t+1) j) = log (bw t j) - Phi g η (rp (bw t) j) := by
        intro j
        have := (rfac (bw t) j).1
        rw [bws, log_mul (bwpos t j).ne' (ne_of_gt (by linarith))]
        unfold Phi; ring
      simp_rw [this]
      rw [sum_sub_distrib, ih, PhiZ]; push_cast; ring
  -- the tracked expert
  set y : ℕ → ℝ := fun t => Y (t % N) with hy
  have yN : ∀ t, t % N < N := fun t => Nat.mod_lt _ N0
  let p : ℕ → Fin (N+1) → ℝ := fun t => Fin.cons (y t) (rp (bw t))
  set f : ℝ → Bool → ℝ := fun q b => 1 - η * g (loss q b) with hf
  have lf : ∀ s : ℝ, 0 ≤ s → loss s false = s := fun s s0 => by
    simp [loss, abs_of_nonneg s0]
  have pb : ∀ t j, 0 ≤ p t j ∧ p t j ≤ 1 := by
    intro t j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [p] using hY _ (yN t)
    · simpa [p, hrp] using Zb ((Tuple.sort (bw t)).symm j)
  have wS : ∀ t (j : Fin N), wt f p (fun _ => false) t j.succ = bw t j := by
    intro t j
    induction t with
    | zero => simp [wt, bw0]
    | succ t ih =>
      have e : p t j.succ = rp (bw t) j := by simp [p]
      have r0 : 0 ≤ rp (bw t) j := (Zb _).1
      simp only [wt]
      rw [ih, bws, e, hf]; simp only [lf _ r0]
  have w0 : ∀ t, wt f p (fun _ => false) t 0 = ∏ τ ∈ range t, (1 - η * g (y τ)) := by
    intro t
    induction t with
    | zero => simp [wt]
    | succ t ih =>
      have e : p t 0 = y t := by simp [p]
      have y0 : 0 ≤ y t := (hY _ (yN t)).1
      simp only [wt]
      rw [ih, prod_range_succ, e, hf]; simp only [lf _ y0]
  have yfac : ∀ τ, 0 < 1 - η * g (y τ) := fun τ =>
    lt_of_lt_of_le (by linarith : (0:ℝ) < 1 - η) (fac _ (gY _ (yN τ)).1 (gY _ (yN τ)).2).1
  have w0pos : ∀ t, 0 < wt f p (fun _ => false) t 0 := fun t => by
    rw [w0]; exact prod_pos fun τ _ => yfac τ
  have Nr : (0:ℝ) < N := by exact_mod_cast N0
  have small : ∀ t j, (1-η) * wt f p (fun _ => false) t 0 ≤ bw t j := by
    intro t j
    have lw : log (wt f p (fun _ => false) t 0) = -∑ τ ∈ range t, Phi g η (y τ) := by
      rw [w0, log_prod (fun τ _ => (yfac τ).ne'), ← sum_neg_distrib]
      simp [Phi]
    have per := periodic (fun i => Phi g η (Y i)) N t N0
      (fun a b hab hb => by
        have u := mul_le_mul_of_nonneg_left (gYanti a b hab hb) η0.le
        have v := (fac _ (gY a (lt_of_le_of_lt hab hb)).1 (gY a (lt_of_le_of_lt hab hb)).2).1
        have := log_le_log (by linarith : (0:ℝ) < 1 - η * g (Y a))
          (by linarith : 1 - η * g (Y a) ≤ 1 - η * g (Y b))
        unfold Phi; linarith)
      (fun a ha => by
        have u := fac _ (gY a ha).1 (gY a ha).2
        have := log_nonpos (by linarith [u.1]) u.2
        unfold Phi; linarith)
    have le : ∑ _j : Fin N, log (wt f p (fun _ => false) t 0) ≤ ∑ j, log (bw t j) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, lw, logsum]
      have := mul_le_mul_of_nonneg_left hPhi (Nat.cast_nonneg (α := ℝ) t)
      simp only [hy] at *
      linarith
    have : Nonempty (Fin N) := ⟨⟨0, N0⟩⟩
    obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty le
    have : wt f p (fun _ => false) t 0 ≤ bw t i := (log_le_log_iff (w0pos t) (bwpos t i)).1 hi
    exact le_trans (mul_le_mul_of_nonneg_left this (by linarith)) (bal t i j)
  have predT : ∀ t, pred f p (fun _ => false) t = true := by
    intro t
    unfold pred
    rw [decide_eq_true_iff, ← sub_nonneg, ← sum_sub_distrib, Fin.sum_univ_succ]
    simp_rw [wS]
    have e0 : p t 0 = y t := by simp [p]
    have es : ∀ j : Fin N, p t j.succ = rp (bw t) j := fun j => by simp [p]
    simp_rw [es]; rw [e0]
    set W := ∑ j, bw t j with hW
    have W0 : 0 ≤ W := sum_nonneg fun j _ => (bwpos t j).le
    have bulk : 2 * δ * W ≤ ∑ j, (bw t j * rp (bw t) j - bw t j * (1 - rp (bw t) j)) := by
      set σ := Tuple.sort (bw t) with hσ
      rw [← Equiv.sum_comp σ]
      have e : ∀ j, rp (bw t) (σ j) = Z j := fun j => by simp [hrp, ← hσ]
      simp_rw [e]
      have mv : Monovary (bw t ∘ σ) (fun j => 2 * Z j - 1) :=
        Monotone.monovary (Tuple.monotone_sort (bw t))
          (fun a b hab => by have := Zmono hab; linarith)
      have ch := mv.sum_mul_sum_le_card_mul_sum
      simp only [Function.comp_apply, Fintype.card_fin] at ch
      rw [Equiv.sum_comp σ (bw t), ← hW] at ch
      have zs : 2 * δ * N ≤ ∑ j, (2 * Z j - 1) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          Zsum (fun s => s)]
        linarith
      have e2 : ∑ j, (bw t (σ j) * Z j - bw t (σ j) * (1 - Z j))
          = ∑ j, bw t (σ j) * (2 * Z j - 1) := sum_congr rfl fun j _ => by ring
      rw [e2]
      refine le_of_mul_le_mul_left ?_ Nr
      nlinarith [mul_le_mul_of_nonneg_left zs W0]
    have tr : -wt f p (fun _ => false) t 0 ≤
        wt f p (fun _ => false) t 0 * y t - wt f p (fun _ => false) t 0 * (1 - y t) := by
      have := mul_nonneg (w0pos t).le (hY _ (yN t)).1
      simp only [hy] at this ⊢
      linarith
    have tw : wt f p (fun _ => false) t 0 ≤ 2 * δ * W := by
      have s : (N:ℝ) * ((1-η) * wt f p (fun _ => false) t 0) ≤ W := by
        have := sum_le_sum (s := univ) (fun j (_ : j ∈ univ) => small t j)
        simpa using this
      have d0 : 0 ≤ 2 * δ := by
        by_contra h
        have h' : 2 * δ < 0 := lt_of_not_ge h
        have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h' Nr) (show (0:ℝ) < 1-η by linarith)
        linarith
      calc wt f p (fun _ => false) t 0 = 1 * wt f p (fun _ => false) t 0 := (one_mul _).symm
        _ ≤ (2 * δ * N * (1-η)) * wt f p (fun _ => false) t 0 :=
            mul_le_mul_of_nonneg_right hN (w0pos t).le
        _ = 2 * δ * ((N:ℝ) * ((1-η) * wt f p (fun _ => false) t 0)) := by ring
        _ ≤ 2 * δ * W := mul_le_mul_of_nonneg_left s d0
    linarith
  refine ⟨N+1, p, 0, pb, ?_, ?_⟩
  · unfold mistakes
    have : ∀ t, (if pred f p (fun _ => false) t = false then (0:ℝ) else 1) = 1 := fun t => by
      rw [predT]; simp
    simp_rw [this]; simp
  · unfold total
    have e : ∀ t, loss (p t 0) false = Y (t % N) := fun t => by
      have : p t 0 = y t := by simp [p]
      rw [this, lf _ (hY _ (yN t)).1]
    simp_rw [e]
    have : ∀ k, ∑ t ∈ range (k * N), Y (t % N) = k * ∑ i ∈ range N, Y i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, sum_range_add, ih]
        have : ∑ i ∈ range N, Y ((k * N + i) % N) = ∑ i ∈ range N, Y i :=
          sum_congr rfl fun i hi => by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (mem_range.1 hi)]
        rw [this]; push_cast; ring
    exact this K

/-! ### The two universal report distributions -/

/-- `min (card of an initial segment)`: how many of the levels satisfy a downward closed test. -/
lemma card_down (P : ℕ → Prop) [DecidablePred P] (hP : ∀ i j, i ≤ j → P j → P i) (M : ℕ) :
    (range M).filter P = range ((range M).filter P).card := by
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases h : P M
    · have : (range (M+1)).filter P = range (M+1) :=
        filter_true_of_mem fun i hi => hP i M (Nat.lt_succ_iff.1 (mem_range.1 hi)) h
      rw [this, card_range]
    · rw [range_add_one, filter_insert, if_neg h]; exact ih

/-- A function of `(number of levels passed)/M` as a sum of its increments. -/
lemma layer (P : ℕ → Prop) [DecidablePred P] (hP : ∀ i j, i ≤ j → P j → P i) (M : ℕ)
    (f : ℝ → ℝ) (f0 : f 0 = 0) :
    f (((range M).filter P).card / M)
      = ∑ k ∈ range M, if P k then f (((k:ℝ)+1)/M) - f (k/M) else 0 := by
  rw [← sum_filter]
  set c := ((range M).filter P).card with hc
  rw [card_down P hP M, ← hc]
  have := sum_range_sub (fun k : ℕ => f ((k:ℝ)/M)) c
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, f0, sub_zero] at this
  exact this.symm

/-- How many of `1, …, N` are at most `c`. -/
lemma card_le_bounds (N : ℕ) (c : ℝ) (c0 : 0 ≤ c) :
    (((range N).filter fun i : ℕ => (i:ℝ)+1 ≤ c).card : ℝ) ≤ c ∧
    min (N:ℝ) (c - 1) ≤ (((range N).filter fun i : ℕ => (i:ℝ)+1 ≤ c).card : ℝ) := by
  have e : (range N).filter (fun i : ℕ => (i:ℝ)+1 ≤ c) = range (min N ⌊c⌋₊) := by
    ext i
    rw [mem_filter, mem_range, mem_range, lt_min_iff]
    refine and_congr_right fun _ => ?_
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff c0]; push_cast; rfl
  rw [e, card_range, Nat.cast_min]
  exact ⟨le_trans (min_le_right _ _) (Nat.floor_le c0),
    min_le_min le_rfl (by linarith [Nat.lt_floor_add_one c])⟩

/-- Share of the bulk whose loss is at least `t`. -/
noncomputable def Fx (a q r t : ℝ) : ℝ :=
  if t ≤ a then 1 else if t ≤ 1/2 then q + (r - q) / t else q

/-- Probability that the tracked expert's loss is at least `t > 0`. -/
noncomputable def Fy (a q r t : ℝ) : ℝ :=
  if t ≤ 1 - a then r else q + (1-r) * (1-t) / t

section
variable {a q r : ℝ} (a0 : 1/4 ≤ a) (a1 : a ≤ 2/5) (q0 : 0 ≤ q) (q1 : q ≤ 1/5)
  (r1 : r ≤ 2/5) (rq : 1/4 ≤ r - q) (hr : r - q = a * (1 - q))
include a0 a1 q0 q1 r1 rq hr

lemma Fx_anti : AntitoneOn (Fx a q r) (Set.Icc 0 1) := by
  have mid : ∀ t, a ≤ t → q + (r-q)/t ≤ 1 := by
    intro t ht
    have t0 : 0 < t := by linarith
    have : (r-q)/t ≤ 1 - q := by
      rw [div_le_iff₀ t0, hr]; nlinarith
    linarith
  have low : ∀ t, 0 < t → q ≤ q + (r-q)/t := fun t t0 => by
    have : 0 ≤ (r-q)/t := div_nonneg (by linarith) t0.le
    linarith
  intro s _ t _ st
  unfold Fx
  split_ifs with h1 h2 h3 h4 h5 <;> try linarith
  · exact mid t (by linarith)
  · exact div_le_div_of_nonneg_left (by linarith) (by linarith) st |> add_le_add_right <| q
  · exact low s (by linarith)

lemma Fy_anti : AntitoneOn (Fy a q r) (Set.Icc 0 1) := by
  have E : ∀ t, 0 < t → (1-r) * (1-t) / t = (1-r) / t - (1-r) := by
    intro t t0; field_simp
  have top : ∀ t, 1 - a ≤ t → q + (1-r) * (1-t) / t ≤ r := by
    intro t ht
    have t0 : 0 < t := by linarith
    have : (1-r) * (1-t) / t ≤ r - q := by
      rw [div_le_iff₀ t0]
      have e : (1-r) = (1-a) * (1-q) := by nlinarith
      rw [e, hr]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 1-q by linarith) (show 0 ≤ t - (1-a) by linarith)]
    linarith
  intro s _ t _ st
  unfold Fy
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith
  · exact top t (by linarith)
  · have s0 : 0 < s := by linarith
    have t0 : 0 < t := by linarith
    rw [E s s0, E t t0]
    have := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1-r by linarith) s0 st
    linarith

lemma Fx_le (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) : q ≤ Fx a q r t ∧ Fx a q r t ≤ 1 := by
  have h := Fx_anti a0 a1 q0 q1 r1 rq hr
  have z : Fx a q r 0 = 1 := by simp [Fx, show (0:ℝ) ≤ a by linarith]
  have o : Fx a q r 1 = q := by
    simp [Fx, show ¬ (1:ℝ) ≤ a by intro h; linarith]
    norm_num
  have u := h ⟨t0, t1⟩ ⟨by norm_num, le_rfl⟩ t1
  have v := h ⟨le_rfl, by norm_num⟩ ⟨t0, t1⟩ t0
  rw [o] at u; rw [z] at v
  exact ⟨u, v⟩

lemma Fy_le (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) : q ≤ Fy a q r t ∧ Fy a q r t ≤ r := by
  have h := Fy_anti a0 a1 q0 q1 r1 rq hr
  have z : Fy a q r 0 = r := by simp [Fy, show (0:ℝ) ≤ 1 - a by linarith]
  have o : Fy a q r 1 = q := by
    simp [Fy, show ¬ (1:ℝ) ≤ 1 - a by intro h; linarith]
  have u := h ⟨t0, t1⟩ ⟨by norm_num, le_rfl⟩ t1
  have v := h ⟨le_rfl, by norm_num⟩ ⟨t0, t1⟩ t0
  rw [o] at u; rw [z] at v
  exact ⟨u, v⟩

lemma int_Fx : ∫ t in (0:ℝ)..1, Fx a q r t = r + (r - q) * (-log (2*a)) := by
  have h := Fx_anti a0 a1 q0 q1 r1 rq hr
  have I : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → IntervalIntegrable (Fx a q r) MeasureTheory.volume u v := by
    intro u v u0 uv v1
    refine AntitoneOn.intervalIntegrable (h.mono ?_)
    rw [Set.uIcc_of_le uv]; exact Set.Icc_subset_Icc u0 v1
  rw [← intervalIntegral.integral_add_adjacent_intervals (I 0 a le_rfl (by linarith) (by linarith))
      (I a 1 (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (I a (1/2) (by linarith) (by linarith) (by norm_num))
      (I (1/2) 1 (by norm_num) (by norm_num) le_rfl)]
  have p1 : ∫ t in (0:ℝ)..a, Fx a q r t = a := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1:ℝ)) (.of_forall fun t ht => ?_)]
    · simp
    · rw [Set.uIoc_of_le (by linarith)] at ht
      simp [Fx, ht.2]
  have p2 : ∫ t in a..(1/2), Fx a q r t = q * (1/2 - a) + (r-q) * log ((1/2)/a) := by
    rw [intervalIntegral.integral_congr_ae (g := fun t => q + (r-q) * t⁻¹) (.of_forall fun t ht => ?_)]
    · have i : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume a (1/2) := by
        refine intervalIntegral.intervalIntegrable_inv (fun t ht => ?_) continuousOn_id
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact ne_of_gt (show (0:ℝ) < t by linarith [ht.1])
      rw [intervalIntegral.integral_add intervalIntegrable_const (i.const_mul _),
        intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by norm_num)]
      simp; ring
    · rw [Set.uIoc_of_le (by linarith)] at ht
      have : ¬ t ≤ a := not_le.2 ht.1
      unfold Fx
      rw [if_neg this, if_pos ht.2, div_eq_mul_inv]
  have p3 : ∫ t in (1/2:ℝ)..1, Fx a q r t = q/2 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => q) (.of_forall fun t ht => ?_)]
    · simp; ring
    · rw [Set.uIoc_of_le (by norm_num)] at ht
      have u : ¬ t ≤ a := by intro h; linarith [ht.1]
      simp only [Fx, if_neg u, if_neg (not_le.2 ht.1)]
  have lg : log ((1/2)/a) = -log (2*a) := by
    rw [← log_inv]; congr 1; field_simp
  rw [p1, p2, p3, lg]
  have : r = a + q * (1-a) := by linear_combination hr
  rw [this]; ring

lemma int_Fy : ∫ t in (0:ℝ)..1, Fy a q r t = (1-a) * r + a * q + (1-r) * (-log (1-a) - a) := by
  have h := Fy_anti a0 a1 q0 q1 r1 rq hr
  have I : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → IntervalIntegrable (Fy a q r) MeasureTheory.volume u v := by
    intro u v u0 uv v1
    refine AntitoneOn.intervalIntegrable (h.mono ?_)
    rw [Set.uIcc_of_le uv]; exact Set.Icc_subset_Icc u0 v1
  rw [← intervalIntegral.integral_add_adjacent_intervals (I 0 (1-a) le_rfl (by linarith) (by linarith))
      (I (1-a) 1 (by linarith) (by linarith) le_rfl)]
  have p1 : ∫ t in (0:ℝ)..(1-a), Fy a q r t = (1-a) * r := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => r) (.of_forall fun t ht => ?_)]
    · simp
    · rw [Set.uIoc_of_le (by linarith)] at ht
      simp only [Fy, if_pos ht.2]
  have p2 : ∫ t in (1-a)..1, Fy a q r t = a * q + (1-r) * (-log (1-a) - a) := by
    rw [intervalIntegral.integral_congr_ae (g := fun t => (q - (1-r)) + (1-r) * t⁻¹)
      (.of_forall fun t ht => ?_)]
    · have i : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume (1-a) 1 := by
        refine intervalIntegral.intervalIntegrable_inv (fun t ht => ?_) continuousOn_id
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact ne_of_gt (show (0:ℝ) < t by linarith [ht.1])
      rw [intervalIntegral.integral_add intervalIntegrable_const (i.const_mul _),
        intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by norm_num),
        one_div, log_inv]
      simp; ring
    · rw [Set.uIoc_of_le (by linarith)] at ht
      have t0 : 0 < t := by linarith [ht.1]
      simp only [Fy, if_neg (not_le.2 ht.1)]
      field_simp; ring
  rw [p1, p2]; ring

lemma Fy_lip (s t : ℝ) (s0 : 1/2 ≤ s) (st : s ≤ t) (t1 : t ≤ 1) :
    Fy a q r s - 4 * (t - s) ≤ Fy a q r t := by
  have s00 : 0 < s := by linarith
  have t0 : 0 < t := by linarith
  have key : (1-r) * (1-s) / s - 4 * (t-s) ≤ (1-r) * (1-t) / t := by
    have e : (1-r) * (1-s) / s - (1-r) * (1-t) / t = (1-r) * (t-s) / (s*t) := by
      field_simp; ring
    have : (1-r) * (t-s) / (s*t) ≤ 4 * (t-s) := by
      rw [div_le_iff₀ (mul_pos s00 t0)]
      have st4 : 1/4 ≤ s * t := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ t - s by linarith) (show 0 ≤ 4 * (s*t) - (1-r) by linarith)]
    linarith
  have h := Fy_anti a0 a1 q0 q1 r1 rq hr
  unfold Fy
  split_ifs with h1 h2 h2
  · linarith
  · -- `s` in the flat part, `t` beyond it
    have e : (1-r) = (1-a) * (1-q) := by nlinarith
    have at_a : q + (1-r) * (1-(1-a)) / (1-a) = r := by
      have : (1:ℝ) - a ≠ 0 := by intro h; linarith
      rw [e]; field_simp; linear_combination (-1:ℝ) * hr
    have u : (1-r) * (1-(1-a)) / (1-a) - (1-r) * (1-t) / t = (1-r) * (t-(1-a)) / ((1-a)*t) := by
      have : (1:ℝ) - a ≠ 0 := by intro h; linarith
      field_simp; ring
    have v : (1-r) * (t-(1-a)) / ((1-a)*t) ≤ 4 * (t-s) := by
      have d : 0 < (1-a) * t := mul_pos (by linarith) t0
      rw [div_le_iff₀ d]
      have st4 : 3/10 ≤ (1-a) * t := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ t - (1-a) by linarith) (show 0 ≤ 4 * ((1-a)*t) - (1-r) by linarith),
        mul_nonneg d.le (show 0 ≤ (1-a) - s by linarith)]
    linarith
  · linarith
  · linarith
end

/-- Left and right Riemann sums of a decreasing function on `[0,1]`. -/
lemma riemann (F : ℝ → ℝ) (hF : AntitoneOn F (Set.Icc 0 1)) (M : ℕ) (M0 : 0 < M) :
    (∑ k ∈ range M, F (((k:ℝ)+1)/M)) ≤ M * ∫ t in (0:ℝ)..1, F t ∧
    M * (∫ t in (0:ℝ)..1, F t) ≤ ∑ k ∈ range M, F ((k:ℝ)/M) := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have A : AntitoneOn (fun u => F (u / M)) (Set.Icc 0 (0 + (M:ℕ))) := by
    intro u hu v hv uv
    rw [zero_add] at hu hv
    refine hF ⟨div_nonneg hu.1 Mr.le, (div_le_one Mr).2 hu.2⟩
      ⟨div_nonneg hv.1 Mr.le, (div_le_one Mr).2 hv.2⟩ ?_
    exact div_le_div_of_nonneg_right uv Mr.le
  have e : ∫ u in (0:ℝ)..(0 + (M:ℕ)), F (u / M) = M * ∫ t in (0:ℝ)..1, F t := by
    rw [intervalIntegral.integral_comp_div F Mr.ne', zero_add, zero_div, div_self Mr.ne',
      smul_eq_mul]
  have l := AntitoneOn.sum_le_integral A
  have u := AntitoneOn.integral_le_sum A
  rw [e] at l u
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at l u
  exact ⟨l, u⟩

set_option maxHeartbeats 1000000 in
-- one long construction
/-- **No symmetric proper rule beats `1/(1 - m/2)`.** -/
theorem lower_general (a m : ℝ) (ha : 3194/10000 ≤ a) (ha' : a ≤ 3196/10000) (hm : 1 ≤ m)
    (hm' : m ≤ 1375/1000) (hL : m * log (2 * a) = -(1 + log (1 - a)))
    (h1 : GA a + m * (1 - a) = 1)
    (g : ℝ → ℝ) (hg : Proper g) (g0 : g 0 = 0) (g1 : g 1 = 1)
    (η : ℝ) (η0 : 0 < η) (η1 : η < 1) (α C : ℝ) (hα : α < 1 / (1 - m/2)) :
    ∃ (n : ℕ) (p : ℕ → Fin n → ℝ) (T : ℕ) (i : Fin n), (∀ t j, 0 ≤ p t j ∧ p t j ≤ 1) ∧
      α * total p (fun _ => false) T i + C
        < mistakes (fun q b => 1 - η * g (loss q b)) p (fun _ => false) T := by
  have m0 : (0:ℝ) < m := by linarith
  set h : ℝ := 1 - m/2 with hh
  have h0 : 0 < h := by rw [hh]; linarith
  set L : ℝ := -log (2*a) with hLd
  have lb3 := log_bounds (3612/10000) (by norm_num) (by norm_num)
  have lb4 := log_bounds (3608/10000) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at lb3 lb4
  have Llo : 447/1000 ≤ L := by
    have : log (2*a) ≤ log (799/1250) := log_le_log (by linarith) (by linarith)
    rw [hLd]; linarith [lb4.2]
  have Lhi : L ≤ 449/1000 := by
    have : log (1597/2500) ≤ log (2*a) := log_le_log (by norm_num) (by linarith)
    rw [hLd]; linarith [lb3.1]
  set D : ℝ := 1 - a - a*L with hD
  have aL1 : a * L ≤ 3196/10000 * (449/1000) := mul_le_mul ha' Lhi (by linarith) (by norm_num)
  have aL0 : 3194/10000 * (447/1000) ≤ a * L := mul_le_mul ha Llo (by norm_num) (by linarith)
  have D0 : 0 < D := by rw [hD]; linarith
  set r : ℝ := (1 - a - 2*a*L) / (2*D) with hr
  set q : ℝ := (r - a) / (1 - a) with hq
  have a1' : (0:ℝ) < 1 - a := by linarith
  have rlo : 36/100 ≤ r := by
    rw [hr, le_div_iff₀ (by linarith only [D0])]; rw [hD]; linarith only [ha, ha', aL0, aL1]
  have rhi : r ≤ 374/1000 := by
    rw [hr, div_le_iff₀ (by linarith only [D0])]; rw [hD]; linarith only [ha, ha', aL0, aL1]
  have qa : q * (1 - a) = r - a := by rw [hq]; field_simp
  have q0 : 0 ≤ q := by rw [hq]; exact div_nonneg (by linarith) a1'.le
  have q1 : q ≤ 1/5 := by rw [hq, div_le_iff₀ a1']; linarith
  have qb : q ≤ 1/10 := by rw [hq, div_le_iff₀ a1']; linarith
  have rq : 1/4 ≤ r - q := by linarith
  have rqe : r - q = a * (1 - q) := by linear_combination -qa
  have A0 : (1:ℝ)/4 ≤ a := by linarith
  have A1 : a ≤ 2/5 := by linarith
  have R1 : r ≤ 2/5 := by linarith
  have mL : m * L = 1 + log (1 - a) := by rw [hLd]; linarith
  have mD : m * (1 - a - L) = a := by
    unfold GA at h1; linear_combination h1 - mL
  have rD : r * (2 * D) = 1 - a - 2*a*L := by rw [hr]; field_simp
  have mean_x : r + (r - q) * L = 1/2 := by
    have e : (r - q) * (1-a) = a * (1 - r) := by linear_combination (-1:ℝ) * a * qa + (1-a) * rqe
    have : (r + (r - q) * L - 1/2) * (1-a) = 0 := by
      have : r * D = (1 - a - 2*a*L)/2 := by linarith
      rw [hD] at this
      linear_combination L * e + this
    rcases mul_eq_zero.1 this with u | u
    · linarith
    · linarith
  have mean_y : (1-a) * r + a * q + (1-r) * (-log (1-a) - a) = h := by
    have G : -log (1-a) - a = 1 - m * (1-a) := by unfold GA at h1; linarith
    have Le : L = 1 - a - a/m := by
      field_simp; linear_combination (-1:ℝ) * mD
    have key : ((1-a) * r + a * q + (1-r) * (1 - m * (1-a)) - h) * (1-a) = 0 := by
      have e1 : r * (2 * (1 - a - a * (1-a-a/m))) = 1 - a - 2*a*(1-a-a/m) := by
        rw [← Le, ← hD]; exact rD
      field_simp at e1
      have e2 : a * q * (1-a) = a * (r - a) := by rw [← qa]; ring
      rw [hh]
      linear_combination e2 + ((1:ℝ)/2) * e1
    rw [G]
    rcases mul_eq_zero.1 key with u | u
    · linarith
    · linarith
  clear_value r q L D h
  -- choice of the accuracy
  set α' := max α 0 with hα'
  have al : α' < 1/h := max_lt hα (by positivity)
  have al0 : 0 ≤ α' := le_max_right _ _
  have gap : 0 < 1 - α' * h := by
    have := (lt_div_iff₀ h0).1 al; linarith
  set ε : ℝ := min (1/20) ((1 - α' * h) / (6 * (α' + 1))) with hε
  have ε0 : 0 < ε := lt_min (by norm_num) (div_pos gap (by linarith))
  have ε1 : ε ≤ 1/20 := min_le_left _ _
  have εg : α' * (h + 3*ε) < 1 := by
    have : ε ≤ (1 - α' * h) / (6 * (α' + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at this
    have : 0 ≤ ε * (1 - α' * h) := mul_nonneg ε0.le gap.le
    have : ε * (6 * (α' + 1)) = 6 * (α' * ε) + 6 * ε := by ring
    have : α' * (h + 3*ε) = α' * h + 3 * (α' * ε) := by ring
    have : 0 ≤ α' * ε := mul_nonneg al0 ε0.le
    linarith only [this, ‹ε * (6 * (α' + 1)) = _›, ‹α' * (h + 3*ε) = _›, ‹ε * (6 * (α' + 1)) ≤ _›, gap, ε0]
  obtain ⟨H, hH⟩ := exists_nat_ge (8/ε)
  obtain ⟨N, hNn⟩ := exists_nat_ge (8/(ε * (1-η)))
  set M := 2 * H with hM
  have h8 : 8 ≤ (H:ℝ) * ε := (div_le_iff₀ ε0).1 hH
  have H0 : 0 < H := by
    rcases Nat.eq_zero_or_pos H with u | u
    · rw [u] at h8; norm_num at h8
    · exact u
  have M0 : 0 < M := by omega
  have Mr : (M:ℝ) = 2 * H := by rw [hM]; push_cast; ring
  have Mr0 : (0:ℝ) < M := by exact_mod_cast M0
  have Mε : 16 ≤ (M:ℝ) * ε := by rw [Mr]; linarith
  have Nη : 8 ≤ (N:ℝ) * (ε * (1-η)) := (div_le_iff₀ (mul_pos ε0 (by linarith))).1 hNn
  have Nε : 8 ≤ (N:ℝ) * ε := by
    have : (N:ℝ) * (ε * (1-η)) ≤ N * ε :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ε0.le (by linarith)) (Nat.cast_nonneg _)
    linarith
  have N0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with u | u
    · rw [u] at Nε; norm_num at Nε
    · exact u
  have Nr : (0:ℝ) < N := by exact_mod_cast N0
  have N160 : (160:ℝ) ≤ N := by
    have : (N:ℝ) * ε ≤ N * (1/20) := mul_le_mul_of_nonneg_left ε1 Nr.le
    linarith
  -- levels and the two report families
  have tk : ∀ k < M, (0:ℝ) < ((k:ℝ)+1)/M ∧ ((k:ℝ)+1)/M ≤ 1 := by
    intro k hk
    refine ⟨by positivity, (div_le_one Mr0).2 (by exact_mod_cast hk)⟩
  set Px : ℕ → ℕ → Prop := fun i k => (i:ℝ)+1 ≤ N * (Fx a q r (((k:ℝ)+1)/M) + ε) ∧ k < M with hPx
  set Py : ℕ → ℕ → Prop := fun i k => (i:ℝ)+1 ≤ N * (Fy a q r (((k:ℝ)+1)/M) + 3*ε) ∧ k < M with hPy
  have down : ∀ (F : ℝ → ℝ), AntitoneOn F (Set.Icc 0 1) → ∀ (c : ℝ) (i : ℕ) (j k : ℕ), j ≤ k →
      ((i:ℝ)+1 ≤ N * (F (((k:ℝ)+1)/M) + c) ∧ k < M) →
      ((i:ℝ)+1 ≤ N * (F (((j:ℝ)+1)/M) + c) ∧ j < M) := by
    intro F hF c i j k jk ⟨u, kM⟩
    have jM : j < M := lt_of_le_of_lt jk kM
    refine ⟨le_trans u (mul_le_mul_of_nonneg_left ?_ Nr.le), jM⟩
    have : F (((k:ℝ)+1)/M) ≤ F (((j:ℝ)+1)/M) := by
      refine hF ⟨(tk j jM).1.le, (tk j jM).2⟩ ⟨(tk k kM).1.le, (tk k kM).2⟩ ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right jk 1) Mr0.le
    linarith
  have Fxa := Fx_anti A0 A1 q0 q1 R1 rq rqe
  have Fya := Fy_anti A0 A1 q0 q1 R1 rq rqe
  have Dx : ∀ i j k, j ≤ k → Px i k → Px i j := fun i j k => down _ Fxa ε i j k
  have Dy : ∀ i j k, j ≤ k → Py i k → Py i j := fun i j k => down _ Fya (3*ε) i j k
  classical
  set X : ℕ → ℝ := fun i => (((range M).filter (Px i)).card : ℝ) / M with hX
  set Y : ℕ → ℝ := fun i => (((range M).filter (Py i)).card : ℝ) / M with hY
  have unit : ∀ (P : ℕ → Prop) [DecidablePred P],
      0 ≤ (((range M).filter P).card : ℝ) / M ∧ (((range M).filter P).card : ℝ) / M ≤ 1 := by
    intro P _
    refine ⟨by positivity, (div_le_one Mr0).2 ?_⟩
    exact_mod_cast le_trans (card_filter_le _ _) (card_range M).le
  have anti : ∀ (F : ℝ → ℝ) (c : ℝ) (i j : ℕ), i ≤ j →
      (((range M).filter fun k : ℕ => (j:ℝ)+1 ≤ N * (F (((k:ℝ)+1)/M) + c) ∧ k < M).card : ℝ) / M
      ≤ (((range M).filter fun k : ℕ => (i:ℝ)+1 ≤ N * (F (((k:ℝ)+1)/M) + c) ∧ k < M).card : ℝ) / M := by
    intro F c i j ij
    refine div_le_div_of_nonneg_right ?_ Mr0.le
    refine Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun k _ ⟨u, v⟩ => ⟨?_, v⟩))
    have : (i:ℝ) ≤ j := by exact_mod_cast ij
    linarith
  -- counts at each level
  set cx : ℕ → ℝ := fun k => ∑ i ∈ range N, if Px i k then (1:ℝ) else 0 with hcx
  set cy : ℕ → ℝ := fun k => ∑ i ∈ range N, if Py i k then (1:ℝ) else 0 with hcy
  have cnt : ∀ (F : ℝ → ℝ) (c : ℝ) (k : ℕ), k < M → 0 ≤ F (((k:ℝ)+1)/M) + c →
      (∑ i ∈ range N, if ((i:ℝ)+1 ≤ N * (F (((k:ℝ)+1)/M) + c) ∧ k < M) then (1:ℝ) else 0)
        ≤ N * (F (((k:ℝ)+1)/M) + c) ∧
      min (N:ℝ) (N * (F (((k:ℝ)+1)/M) + c) - 1) ≤
        ∑ i ∈ range N, if ((i:ℝ)+1 ≤ N * (F (((k:ℝ)+1)/M) + c) ∧ k < M) then (1:ℝ) else 0 := by
    intro F c k kM c0
    simp only [and_iff_left kM, sum_boole]
    exact card_le_bounds N _ (mul_nonneg Nr.le c0)
  have Bx : ∀ k < M, cx k ≤ N * (Fx a q r (((k:ℝ)+1)/M) + ε) ∧
      N * Fx a q r (((k:ℝ)+1)/M) - 1 + (if H ≤ k then N * ε else 0) ≤ cx k := by
    intro k kM
    have fb := Fx_le A0 A1 q0 q1 R1 rq rqe _ (tk k kM).1.le (tk k kM).2
    have c := cnt (Fx a q r) ε k kM (by linarith [fb.1])
    refine ⟨c.1, le_trans (le_min ?_ ?_) c.2⟩
    · split_ifs with u
      · have : ¬ ((k:ℝ)+1)/M ≤ 1/2 := by
          rw [not_le, lt_div_iff₀ Mr0, Mr]
          have : (H:ℝ) ≤ k := by exact_mod_cast u
          linarith
        have e : Fx a q r (((k:ℝ)+1)/M) = q := by
          unfold Fx
          rw [if_neg (fun v => this (by linarith)), if_neg this]
        rw [e]
        have : (N:ℝ) * (q + ε) ≤ N * 1 := mul_le_mul_of_nonneg_left (by linarith) Nr.le
        linarith
      · have : (N:ℝ) * Fx a q r (((k:ℝ)+1)/M) ≤ N * 1 := mul_le_mul_of_nonneg_left fb.2 Nr.le
        linarith
    · have : 0 ≤ (N:ℝ) * ε := by linarith
      split_ifs <;> nlinarith
  have By : ∀ k < M, cy k ≤ N * (Fy a q r (((k:ℝ)+1)/M) + 3*ε) ∧
      N * (Fy a q r (((k:ℝ)+1)/M) + 3*ε) - 1 ≤ cy k := by
    intro k kM
    have fb := Fy_le A0 A1 q0 q1 R1 rq rqe _ (tk k kM).1.le (tk k kM).2
    have c := cnt (Fy a q r) (3*ε) k kM (by linarith [fb.1])
    refine ⟨c.1, le_trans (le_min ?_ le_rfl) c.2⟩
    have : (N:ℝ) * (Fy a q r (((k:ℝ)+1)/M) + 3*ε) ≤ N * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [fb.2]) Nr.le
    linarith
  -- sums over the experts through the levels
  have lay : ∀ (P : ℕ → ℕ → Prop) [∀ i, DecidablePred (P i)],
      (∀ i j k, j ≤ k → P i k → P i j) → ∀ f : ℝ → ℝ, f 0 = 0 →
      ∑ i ∈ range N, f ((((range M).filter (P i)).card : ℝ) / M)
        = ∑ k ∈ range M, (f (((k:ℝ)+1)/M) - f (k/M)) * ∑ i ∈ range N, if P i k then (1:ℝ) else 0 := by
    intro P _ dP f f0
    simp_rw [fun i => layer (P i) (dP i) M f f0, mul_sum, mul_ite, mul_one, mul_zero]
    exact sum_comm
  have SX : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i ∈ range N, f (X i)
      = ∑ k ∈ range M, (f (((k:ℝ)+1)/M) - f (k/M)) * cx k := fun f f0 => lay Px Dx f f0
  have SY : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i ∈ range N, f (Y i)
      = ∑ k ∈ range M, (f (((k:ℝ)+1)/M) - f (k/M)) * cy k := fun f f0 => lay Py Dy f f0
  clear_value cx cy X Y
  have tele : ∑ k ∈ range M, ((((k:ℝ)+1)/M) - (k:ℝ)/M) = 1 := by
    have e : ∀ k : ℕ, ((k:ℝ)+1)/M - (k:ℝ)/M = 1/M := fun k => by ring
    simp_rw [e]; rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have stepsum : ∀ c : ℕ → ℝ, ∑ k ∈ range M, ((((k:ℝ)+1)/M) - (k:ℝ)/M) * c k
      = (∑ k ∈ range M, c k) / M := by
    intro c
    rw [sum_div]; exact sum_congr rfl fun k _ => by ring
  -- the mean of the bulk is above 1/2
  have mx : (1/2 + ε/4) * N ≤ ∑ i ∈ range N, X i := by
    have e := SX id rfl
    simp only [id] at e
    rw [e, stepsum, le_div_iff₀ Mr0]
    have low : ∑ k ∈ range M, (N * Fx a q r (((k:ℝ)+1)/M) - 1 + (if H ≤ k then (N:ℝ) * ε else 0))
        ≤ ∑ k ∈ range M, cx k := sum_le_sum fun k hk => (Bx k (mem_range.1 hk)).2
    have half : ∑ k ∈ range M, (if H ≤ k then (N:ℝ) * ε else 0) = H * (N * ε) := by
      rw [← sum_filter]
      have : (range M).filter (fun k => H ≤ k) = Ico H M := by
        ext k; simp [and_comm]
      rw [this, sum_const, Nat.card_Ico, nsmul_eq_mul, show M - H = H by omega]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, half] at low
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at low
    have R := (riemann _ Fxa M M0).2
    rw [int_Fx A0 A1 q0 q1 R1 rq rqe, ← hLd, mean_x] at R
    have shift : ∑ k ∈ range M, Fx a q r ((k:ℝ)/M)
        ≤ ∑ k ∈ range M, Fx a q r (((k:ℝ)+1)/M) + 1 := by
      have s := sum_range_sub (fun k : ℕ => Fx a q r ((k:ℝ)/M)) M
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div] at s
      rw [sum_sub_distrib, div_self Mr0.ne'] at s
      have z : Fx a q r 0 = 1 := by simp [Fx, show (0:ℝ) ≤ a by linarith]
      have o := (Fx_le A0 A1 q0 q1 R1 rq rqe 1 (by norm_num) le_rfl).1
      linarith
    have S : (M:ℝ)/2 - 1 ≤ ∑ k ∈ range M, Fx a q r (((k:ℝ)+1)/M) := by linarith
    have S' := mul_le_mul_of_nonneg_left S Nr.le
    have e1 : (N:ℝ) * 8 ≤ N * (M * ε / 2) := mul_le_mul_of_nonneg_left (by linarith) Nr.le
    have e2 : (M:ℝ) * 8 ≤ M * (N * ε) := mul_le_mul_of_nonneg_left Nε Mr0.le
    have e3 : (H:ℝ) * (N * ε) = M * (N * ε) / 2 := by rw [Mr]; ring
    linarith only [low, S', e1, e2, e3]
  have my : ∑ i ∈ range N, Y i ≤ N * (h + 3*ε) := by
    have e := SY id rfl
    simp only [id] at e
    rw [e, stepsum, div_le_iff₀ Mr0]
    have up : ∑ k ∈ range M, cy k ≤ ∑ k ∈ range M, (N:ℝ) * (Fy a q r (((k:ℝ)+1)/M) + 3*ε) :=
      sum_le_sum fun k hk => (By k (mem_range.1 hk)).1
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at up
    have R := (riemann _ Fya M M0).1
    rw [int_Fy A0 A1 q0 q1 R1 rq rqe, mean_y] at R
    have := mul_le_mul_of_nonneg_left R Nr.le
    linarith only [up, this]
  -- the tracked expert is penalised at least as much as the bulk
  have Phi0 : Phi g η 0 = 0 := by simp [Phi, g0]
  have compare : ∑ i ∈ range N, Phi g η (X i) ≤ ∑ i ∈ range N, Phi g η (Y i) := by
    rw [SX _ Phi0, SY _ Phi0, ← sub_nonneg, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    set u : ℕ → ℝ := fun k => (Phi g η (((k:ℝ)+1)/M) - Phi g η (k/M)) * (cy k - cx k) with hu
    change 0 ≤ ∑ k ∈ range M, u k
    have split : ∑ k ∈ range M, u k = ∑ k ∈ range H, (u k + u (M - 1 - k)) := by
      rw [sum_add_distrib]
      have e : M = H + H := by omega
      conv_lhs => rw [e, sum_range_add]
      congr 1
      rw [← sum_range_reflect (fun k => u (H + k)) H]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      congr 1; omega
    rw [split]
    refine sum_nonneg fun k hk => ?_
    have kH := mem_range.1 hk
    have kM : k < M := by omega
    have k'M : M - 1 - k < M := by omega
    set z : ℝ := ((k:ℝ)+1)/M with hz
    set x : ℝ := (k:ℝ)/M with hx
    have c1 : (((M-1-k : ℕ) : ℝ)+1)/M = 1 - x := by
      have e : M - 1 - k + 1 = M - k := by omega
      have : (((M-1-k : ℕ) : ℝ)+1) = M - k := by
        rw [← Nat.cast_add_one, e, Nat.cast_sub kM.le]
      rw [this, hx]; field_simp
    have c2 : ((M-1-k : ℕ) : ℝ)/M = 1 - z := by
      have e : M - 1 - k + (k+1) = M := by omega
      have : ((M-1-k : ℕ) : ℝ) = M - (k+1) := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast e
      rw [this, hz]; field_simp
    have x0 : 0 ≤ x := by positivity
    have xz : x ≤ z := div_le_div_of_nonneg_right (by linarith) Mr0.le
    have z0 : 0 < z := (tk k kM).1
    have z2 : z ≤ 1/2 := by
      rw [hz, div_le_iff₀ Mr0, Mr]
      have : (k:ℝ)+1 ≤ H := by exact_mod_cast kH
      linarith
    have zx : z - x = 1/M := by rw [hz, hx]; ring
    have M16 : 1/(M:ℝ) ≤ ε/16 := by
      rw [div_le_iff₀ Mr0]; linarith
    have bx := Bx k kM
    have bx' := Bx (M-1-k) k'M
    have cyz := By k kM
    have cy' := By (M-1-k) k'M
    rw [← hz] at bx cyz
    rw [c1] at bx' cy'
    have z'gt : ¬ 1 - x ≤ 1/2 := by
      rw [not_le]
      have : x < z := by
        have : (0:ℝ) < 1/M := by positivity
        linarith
      linarith
    have Fx' : Fx a q r (1-x) = q := by
      unfold Fx
      rw [if_neg (fun v => z'gt (by linarith)), if_neg z'gt]
    have x1 : x ≤ 1/2 := le_trans xz z2
    have Fyz : Fy a q r z = r := by
      unfold Fy; rw [if_pos (by linarith)]
    have Fylow := (Fy_le A0 A1 q0 q1 R1 rq rqe (1-x) (by linarith) (by linarith)).1
    have lip := Fy_lip A0 A1 q0 q1 R1 rq rqe (1-z) (1-x) (by linarith) (by linarith) (by linarith)
    have Fzlow : 2*r - q ≤ Fx a q r z := by
      have m1 : Fx a q r (1/2) = 2*r - q := by
        unfold Fx
        rw [if_neg (by intro v; linarith), if_pos le_rfl]; ring
      have := Fxa ⟨z0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ z2
      linarith
    -- balance of the two continuous distributions
    have zero : z * (r - Fx a q r z) + (1-z) * (Fy a q r (1-z) - q) = 0 := by
      rcases le_or_gt z a with u | u
      · have e1 : Fx a q r z = 1 := by unfold Fx; rw [if_pos u]
        have e2 : Fy a q r (1-z) = q + (1-r) * (1-(1-z)) / (1-z) := by
          unfold Fy
          split_ifs with v
          · have za : z = a := le_antisymm u (by linarith)
            rw [za]
            have : (1:ℝ) - a ≠ 0 := by intro h; linarith
            field_simp
            first
              | linear_combination qa
              | linear_combination (-1:ℝ) * qa
          · rfl
        have : (1:ℝ) - z ≠ 0 := by intro h; linarith
        rw [e1, e2]; field_simp; ring
      · have e1 : Fx a q r z = q + (r-q)/z := by
          unfold Fx; rw [if_neg (not_le.2 u), if_pos z2]
        have e2 : Fy a q r (1-z) = r := by unfold Fy; rw [if_pos (by linarith)]
        rw [e1, e2]; field_simp; ring
    have Nε' : 1 ≤ (N:ℝ) * ε / 8 := by linarith
    have d1 : cy k - cx k ≤ 0 := by
      have a1 := cyz.1
      have a2 := bx.2
      rw [Fyz] at a1
      rw [if_neg (by omega), add_zero] at a2
      have : (N:ℝ) * (r + 3*ε) ≤ N * (Fx a q r z - 1/10) :=
        mul_le_mul_of_nonneg_left (by linarith only [Fzlow, rq, ε1]) Nr.le
      linarith only [a1, a2, this, N160]
    have d2 : 0 ≤ cy (M-1-k) - cx (M-1-k) := by
      have a1 := cy'.2
      have a2 := bx'.1
      rw [Fx'] at a2
      have : (N:ℝ) * (q + ε) + N * ε ≤ N * (Fy a q r (1-x) + 3*ε) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith only [Fylow, ε0]) Nr.le
      linarith only [a1, a2, this, Nε]
    have d3 : 0 ≤ z * (cy k - cx k) + (1-z) * (cy (M-1-k) - cx (M-1-k)) := by
      have l1 : N * (r + 3*ε) - 1 - N * (Fx a q r z + ε) ≤ cy k - cx k := by
        have a1 := cyz.2; rw [Fyz] at a1; linarith [bx.1]
      have l2 : N * (Fy a q r (1-z) - 4/M + 3*ε) - 1 - N * (q + ε) ≤ cy (M-1-k) - cx (M-1-k) := by
        have a1 := cy'.2
        have a2 := bx'.1; rw [Fx'] at a2
        have : (N:ℝ) * (Fy a q r (1-z) - 4/M + 3*ε) ≤ N * (Fy a q r (1-x) + 3*ε) := by
          have e : 4 * ((1-x) - (1-z)) = 4/M := by
            rw [show (1-x) - (1-z) = z - x by ring, zx]; ring
          exact mul_le_mul_of_nonneg_left (by linarith only [lip, e]) Nr.le
        linarith only [a1, a2, this]
      have m1 := mul_le_mul_of_nonneg_left l1 z0.le
      have m2 := mul_le_mul_of_nonneg_left l2 (show (0:ℝ) ≤ 1-z by linarith only [z2])
      refine le_trans ?_ (add_le_add m1 m2)
      have e : z * (N * (r + 3*ε) - 1 - N * (Fx a q r z + ε))
          + (1-z) * (N * (Fy a q r (1-z) - 4/M + 3*ε) - 1 - N * (q + ε))
          = N * (z * (r - Fx a q r z) + (1-z) * (Fy a q r (1-z) - q) + 2*ε - (1-z) * (4/M)) - 1 := by
        ring
      rw [e, zero]
      have : (1-z) * (4/(M:ℝ)) ≤ ε/4 := by
        have e4 : 4/(M:ℝ) = 4 * (1/M) := by ring
        have : (0:ℝ) ≤ 4/M := by positivity
        have : (1-z) * (4/(M:ℝ)) ≤ 1 * (4/M) := mul_le_mul_of_nonneg_right (by linarith only [z0]) this
        linarith only [this, e4, M16]
      have : (N:ℝ) * ε ≤ N * (0 + 2*ε - (1-z) * (4/M)) :=
        mul_le_mul_of_nonneg_left (by linarith only [this, ε0]) Nr.le
      linarith only [this, Nε]
    have := pair_ineq hg g0 g1 η η0 η1 x z _ _ x0 xz z0 z2 d1 d2 d3
    have e : u k + u (M-1-k) = (Phi g η z - Phi g η x) * (cy k - cx k)
        + (Phi g η (1-x) - Phi g η (1-z)) * (cy (M-1-k) - cx (M-1-k)) := by
      simp only [hu]; rw [c1, c2]
    rw [e]; exact this
  -- play the game
  have mono := proper_mono hg
  have gu : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ g s ∧ g s ≤ 1 := fun s s0 s1 =>
    ⟨g0 ▸ mono 0 s le_rfl s0 s1, g1 ▸ mono s 1 s0 s1 le_rfl⟩
  have Xb : ∀ i, 0 ≤ X i ∧ X i ≤ 1 := fun i => by rw [hX]; exact unit (Px i)
  have Yb : ∀ i, 0 ≤ Y i ∧ Y i ≤ 1 := fun i => by rw [hY]; exact unit (Py i)
  have Xan : ∀ i j, i ≤ j → X j ≤ X i := fun i j ij => by rw [hX]; exact anti (Fx a q r) ε i j ij
  have Yan : ∀ i j, i ≤ j → Y j ≤ Y i := fun i j ij => by rw [hY]; exact anti (Fy a q r) (3*ε) i j ij
  obtain ⟨K, hK⟩ := exists_nat_gt (C / (N * (1 - α' * (h + 3*ε))))
  have play := game (g := g) η η0 η1 N N0 X Y (ε/4)
    (fun i _ => Xb i) (fun i _ => Yb i)
    (fun i _ => gu _ (Xb i).1 (Xb i).2) (fun i _ => gu _ (Yb i).1 (Yb i).2)
    (fun i j ij _ => Xan i j ij) (fun i j ij _ => Yan i j ij)
    (fun i _ j _ u => mono _ _ (Xb i).1 u (Xb j).2)
    (fun i j ij _ => mono _ _ (Yb j).1 (Yan i j ij) (Yb i).2)
    mx (by
      have : 2 * (ε/4) * (N:ℝ) * (1-η) = (N * (ε * (1-η))) / 2 := by ring
      rw [this]; linarith)
    compare K
  obtain ⟨n, p, i, pb, mis, tot⟩ := play
  refine ⟨n, p, K*N, i, pb, ?_⟩
  rw [mis, tot]
  have d : 0 < (N:ℝ) * (1 - α' * (h + 3*ε)) := mul_pos Nr (by linarith)
  have C1 := (div_lt_iff₀ d).1 hK
  have S0 : 0 ≤ ∑ i ∈ range N, Y i := sum_nonneg fun i _ => (Yb i).1
  have le1 : α * (K * ∑ i ∈ range N, Y i) ≤ α' * (K * (N * (h + 3*ε))) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) S0))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left my (Nat.cast_nonneg _)) al0)
  push_cast
  have C2 : C < K * N * (1 - α' * (h + 3*ε)) := by rw [mul_assoc]; exact C1
  linarith only [le1, C2]

/-- **The exact constant.** There is one number `k = 1 - m/2`, with `(a, m)` solving the two
displayed equations, such that
(i) for *every* symmetric proper penalty and every learning rate, weighted majority cannot
guarantee a factor below `1/k`;
(ii) one strictly proper penalty guarantees the factor `(-log(1-η)/η)/k`, which tends to `1/k`.
Moreover `3.18 < 1/k < 3.21`. -/
theorem exact_constant : ∃ a m : ℝ,
    m * log (2 * a) = -(1 + log (1 - a)) ∧ -log (1 - a) - a + m * (1 - a) = 1 ∧
    318/100 < 1 / (1 - m/2) ∧ 1 / (1 - m/2) < 321/100 ∧
    (∀ g : ℝ → ℝ, Proper g → g 0 = 0 → g 1 = 1 → ∀ η : ℝ, 0 < η → η < 1 →
      ∀ α C : ℝ, α < 1 / (1 - m/2) →
      ∃ (n : ℕ) (p : ℕ → Fin n → ℝ) (T : ℕ) (i : Fin n), (∀ t j, 0 ≤ p t j ∧ p t j ≤ 1) ∧
        α * total p (fun _ => false) T i + C
          < mistakes (fun q b => 1 - η * g (loss q b)) p (fun _ => false) T) ∧
    (∃ g : ℝ → ℝ, Proper g ∧ g 0 = 0 ∧ g 1 = 1 ∧
      ∀ (η : ℝ), 0 < η → η < 1/2 → ∀ (n : ℕ) (p : ℕ → Fin n → ℝ) (r : ℕ → Bool),
        (∀ t j, 0 ≤ p t j ∧ p t j ≤ 1) → ∀ (T : ℕ) (i : Fin n),
        mistakes (fun q b => 1 - η * g (loss q b)) p r T
          ≤ (-log (1 - η) / η) * total p r T i / (1 - m/2) + log n / (η * (1 - m/2))) := by
  obtain ⟨a, m, ha, ha', hm, hm', hL, h1⟩ := exists_param
  have props := gst_props ha ha' hm hm' hL h1
  have hk : GA a + m * (1/2 - a) = 1 - m/2 := by linarith
  have k0 : 0 < 1 - m/2 := by linarith
  have mlo : 1372/1000 ≤ m := by
    have l1 := log_bounds (3196/10000) (by norm_num) (by norm_num)
    norm_num [sum_range_succ] at l1
    have : log (1701/2500) ≤ log (1 - a) := log_le_log (by norm_num) (by linarith)
    have : -(3196/10000 : ℝ) - 0 ≤ 0 := by norm_num
    have g' : -log (1 - a) - a + m * (1 - a) = 1 := h1
    by_contra u
    have u' : m < 1372/1000 := lt_of_not_ge u
    have : m * (1 - a) ≤ 1372/1000 * (1 - a) := mul_le_mul_of_nonneg_right u'.le (by linarith)
    have low : log (1 - a) ≤ -a + m * (1-a) - 1 := by linarith
    have : log (3403/5000) - (1/(1-3194/10000 : ℝ)) * 0 ≤ log (3403/5000) := by simp
    have up : -log (1 - a) ≤ -log (1701/2500) := by linarith
    norm_num at l1
    linarith [l1.2]
  refine ⟨a, m, hL, h1, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ k0]; linarith
  · rw [div_lt_iff₀ k0]; linarith
  · intro g hg g0 g1 η η0 η1 α C hα
    exact lower_general a m ha ha' hm hm' hL h1 g hg g0 g1 η η0 η1 α C hα
  · refine ⟨gst a m, ?_, ?_, ?_, ?_⟩
    · intro b p b0 b1 p0 p1
      rcases eq_or_ne p b with h | h
      · rw [h]
      · exact (gst_proper ha ha' hm hL b p b0 b1 p0 p1 h).le
    · have : (0:ℝ) ≤ a := by linarith
      simp [gst, this]
    · have q1 : ¬ (1:ℝ) ≤ a := by intro h; linarith
      have q2 : ¬ (1:ℝ) ≤ 1 - a := by intro h; linarith
      simp only [gst, if_neg q1, if_neg q2, if_neg (show ¬ (1:ℝ) ≤ 1/2 by norm_num)]
    · intro η hη0 hη1 n p r hp T i
      refine upper_bound (gst a m) (1 - m/2) m k0 (by linarith)
        (fun s s0 s1 => ⟨(props s s0 s1).1, (props s s0 s1).2.1⟩)
        (fun s s0 s1 => ?_) η hη0 hη1 p r hp T i
      rw [← hk]; exact (props s s0 s1).2.2

/-- Nonvacuity: the quadratic penalty satisfies the hypotheses of the lower bound. -/
example : Proper (fun s => s^2) ∧ (fun s : ℝ => s^2) 0 = 0 ∧ (fun s : ℝ => s^2) 1 = 1 := by
  refine ⟨fun b p _ _ _ _ => ?_, by norm_num, by norm_num⟩
  nlinarith [sq_nonneg (p - b)]

end SelfishExperts

#print axioms SelfishExperts.spherical_lower
#print axioms SelfishExperts.lower_general
#print axioms SelfishExperts.exact_constant
