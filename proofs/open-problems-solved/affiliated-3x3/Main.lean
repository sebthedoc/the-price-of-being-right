/-
  Aff3x3.lean — Lean 4.36 formalization extending Anderson & Holmberg (2023/2024),
  EPRG WP 2310, Sec. 2.4, p. 10 ("affiliated-signals model") beyond 2×2:

    Part 1: n = 2 bidders, ANY m ≥ 1 signals (instantiated to m = 3 with strictly
            TP₂ 3×3 prior).
      - `sym_pure_bne_unique_2xm` & `sym_pure_bne_unique_2x3`:
          In continuous-bid UP-HRB with ANY symmetric affiliated prior (weak TP₂
          suffices; strictly TP₂ verified for `exPrior3x3`) and ANY symmetric
          strictly increasing common-value matrix v : Fin m → Fin m → ℚ,
          the UNIQUE symmetric pure-strategy BNE over ALL bids in ℚ is
            b*(s) = v(s, s).
      - `sym_pure_bne_exists_2xm`:
          Existence of b*(s) = v(s, s) as an exact symmetric pure-strategy BNE.
      - `ex_2x3_two_distinct_bnes`:
          Non-uniqueness among general (asymmetric) pure-strategy BNEs for n=2, m=3:
          both ((1,5,9),(1,5,9)) and ((1,6,8),(2,4,9)) are exact BNEs.

    Part 2: n = 3 bidders, m = 2 signals, stochastic supply Q ∈ {1, 2}.
      - `exPrior3b2s_strictly_affiliated`:
          Exact verification of strict affiliation p(x ∨ y) p(x ∧ y) > p(x) p(y)
          for ALL incomparable pairs x, y ∈ {0,1}³ (de Finetti mixture).
      - `ex_n3_m2_sym_bne_continuum`:
          EXACT CONTINUUM of distinct continuous-bid SYMMETRIC pure-strategy BNEs
          b = (1, b₁) for ALL b₁ ∈ [361/77, 491/103] at r = P(Q=1) = 1/4, with
          symmetric common values v(s) = 1 + 2·max(0, s₀+s₁+s₂−1).
      - `ex_n3_m2_two_distinct_sym_bnes`:
          Explicit witness pair (1, 47/10) ≠ (1, 19/4).

    Part 3: n = 3 bidders, m = 2 signals, sharp non-existence threshold at r = 1/2
            for strictly increasing common values (3-way tie-breaking asymmetry).

  Zero `sorry`, zero warnings target.
-/

import Mathlib.Tactic

namespace AffiliatedAuction3x3

/-! ## Common helper: uniform random tie-breaking win probability for n = 2 -/

/-- Win probability under uniform random tie-breaking for 2 bidders, Q = 1. -/
def winProb (b y : ℚ) : ℚ :=
  if b < y then 0 else if b = y then (1 / 2 : ℚ) else 1

lemma winProb_nonneg (b y : ℚ) : 0 ≤ winProb b y := by
  unfold winProb; split_ifs <;> norm_num

lemma winProb_le_one (b y : ℚ) : winProb b y ≤ 1 := by
  unfold winProb; split_ifs <;> norm_num

lemma winProb_eq_zero_of_lt {b y : ℚ} (h : b < y) : winProb b y = 0 := by
  unfold winProb; simp [h]

lemma winProb_eq_half_of_eq {b y : ℚ} (h : b = y) : winProb b y = (1 / 2 : ℚ) := by
  unfold winProb; simp [h]

lemma winProb_eq_one_of_gt {b y : ℚ} (h : y < b) : winProb b y = 1 := by
  unfold winProb
  have h1 : ¬ b < y := not_lt.mpr (le_of_lt h)
  have h2 : b ≠ y := ne_of_gt h
  simp [h1, h2]

/-! ## Part 1: General n = 2, arbitrary m signals (and m = 3 instance) -/

/-- Symmetric m × m positive affiliated (TP₂) joint prior. -/
structure SymAffPrior (m : ℕ) where
  p : Fin m → Fin m → ℚ
  pos : ∀ s t, 0 < p s t
  sym : ∀ s t, p s t = p t s
  sum_one : ∑ s : Fin m, ∑ t : Fin m, p s t = 1
  tp2 : ∀ s1 s2 t1 t2 : Fin m, s1 < s2 → t1 < t2 →
    p s1 t2 * p s2 t1 ≤ p s1 t1 * p s2 t2

/-- Strict TP₂ (strict affiliation on all 2×2 submatrices). -/
def SymAffPrior.StrictlyTP2 {m : ℕ} (P : SymAffPrior m) : Prop :=
  ∀ s1 s2 t1 t2 : Fin m, s1 < s2 → t1 < t2 →
    P.p s1 t2 * P.p s2 t1 < P.p s1 t1 * P.p s2 t2

/-- Unnormalized conditional excess payoff (scaled by P(s) / r) for bidder 1
    in the 2-bidder, m-signal continuous-bid UP-HRB auction. -/
def unnormPayoff2 {m : ℕ} (P : SymAffPrior m) (v : Fin m → Fin m → ℚ)
    (s : Fin m) (opp : Fin m → ℚ) (bid : ℚ) : ℚ :=
  ∑ t : Fin m, P.p s t * winProb bid (opp t) * (v s t - opp t)

/-- Pure-strategy Bayes-Nash equilibrium over ALL continuous (rational) bids
    for n = 2, m signals. -/
def IsPureBNE2 {m : ℕ} (P : SymAffPrior m) (v : Fin m → Fin m → ℚ)
    (b1 b2 : Fin m → ℚ) : Prop :=
  (∀ s : Fin m, ∀ alt : ℚ,
    unnormPayoff2 P v s b2 alt ≤ unnormPayoff2 P v s b2 (b1 s)) ∧
  (∀ s : Fin m, ∀ alt : ℚ,
    unnormPayoff2 P v s b1 alt ≤ unnormPayoff2 P v s b1 (b2 s))

/-- Local perturbation lemma: in any symmetric pure-strategy BNE for n = 2,
    the jump sum over every pooling set S = {t | b t = b s} must vanish. -/
lemma pool_jump_eq_zero {m : ℕ} (P : SymAffPrior m) (v : Fin m → Fin m → ℚ)
    (b : Fin m → ℚ) (heq : IsPureBNE2 P v b b) (s : Fin m) :
    ∑ t ∈ Finset.univ.filter (fun t => b t = b s), P.p s t * (v s t - b s) = 0 := by
  set x := b s with hx_def
  set S := Finset.univ.filter (fun t : Fin m => b t = x) with hS_def
  set off := (Finset.univ.filter (fun t : Fin m => b t ≠ x)).image (fun t => |b t - x|)
    with hoff_def
  -- Choose ε > 0 strictly smaller than |b t - x| for every t with b t ≠ x
  have hε_exists : ∃ ε : ℚ, 0 < ε ∧ ∀ t : Fin m, b t ≠ x → ε < |b t - x| := by
    by_cases hne : off.Nonempty
    · refine ⟨off.min' hne / 2, ?_, ?_⟩
      · have hpos : 0 < off.min' hne := by
          obtain ⟨t, ht, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem off hne)
          rw [← hmin]
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp ht).2)
        linarith
      · intro t hneq
        have hmem : |b t - x| ∈ off :=
          Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hneq⟩, rfl⟩
        have hle : off.min' hne ≤ |b t - x| := Finset.min'_le off _ hmem
        have hpos : 0 < off.min' hne := by
          obtain ⟨u, hu, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem off hne)
          rw [← hmin]
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hu).2)
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, by norm_num, ?_⟩
      intro t hneq
      have hmem : |b t - x| ∈ off :=
        Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hneq⟩, rfl⟩
      rw [hne] at hmem
      simp at hmem
  obtain ⟨ε, hε_pos, hε_lt⟩ := hε_exists
  -- Helper: difference between payoff at x and x - ε equals (1/2) * jump sum
  have h_dn_eq : unnormPayoff2 P v s b x - unnormPayoff2 P v s b (x - ε) =
      (1 / 2 : ℚ) * ∑ t ∈ S, P.p s t * (v s t - x) := by
    unfold unnormPayoff2
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsplit : ∀ t : Fin m,
        P.p s t * winProb x (b t) * (v s t - b t) -
        P.p s t * winProb (x - ε) (b t) * (v s t - b t) =
        if b t = x then (1 / 2 : ℚ) * (P.p s t * (v s t - x)) else 0 := by
      intro t
      by_cases hbt : b t = x
      · simp only [hbt, ite_true]
        rw [winProb_eq_half_of_eq rfl, winProb_eq_zero_of_lt (by linarith)]
        ring
      · simp only [hbt, ite_false]
        have hgap : ε < |b t - x| := hε_lt t hbt
        rcases lt_or_gt_of_ne hbt with hlt | hgt
        · rw [abs_of_neg (by linarith)] at hgap
          rw [winProb_eq_one_of_gt hlt, winProb_eq_one_of_gt (by linarith)]
          ring
        · rw [abs_of_pos (by linarith)] at hgap
          rw [winProb_eq_zero_of_lt hgt, winProb_eq_zero_of_lt (by linarith)]
          ring
    simp_rw [hsplit]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  -- Helper: difference between payoff at x and x + ε equals -(1/2) * jump sum
  have h_up_eq : unnormPayoff2 P v s b x - unnormPayoff2 P v s b (x + ε) =
      -(1 / 2 : ℚ) * ∑ t ∈ S, P.p s t * (v s t - x) := by
    unfold unnormPayoff2
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsplit : ∀ t : Fin m,
        P.p s t * winProb x (b t) * (v s t - b t) -
        P.p s t * winProb (x + ε) (b t) * (v s t - b t) =
        if b t = x then -(1 / 2 : ℚ) * (P.p s t * (v s t - x)) else 0 := by
      intro t
      by_cases hbt : b t = x
      · simp only [hbt, ite_true]
        rw [winProb_eq_half_of_eq rfl, winProb_eq_one_of_gt (by linarith)]
        ring
      · simp only [hbt, ite_false]
        have hgap : ε < |b t - x| := hε_lt t hbt
        rcases lt_or_gt_of_ne hbt with hlt | hgt
        · rw [abs_of_neg (by linarith)] at hgap
          rw [winProb_eq_one_of_gt hlt, winProb_eq_one_of_gt (by linarith)]
          ring
        · rw [abs_of_pos (by linarith)] at hgap
          rw [winProb_eq_zero_of_lt hgt, winProb_eq_zero_of_lt (by linarith)]
          ring
    simp_rw [hsplit]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have h_dn : 0 ≤ unnormPayoff2 P v s b x - unnormPayoff2 P v s b (x - ε) := by
    linarith [heq.1 s (x - ε)]
  have h_up : 0 ≤ unnormPayoff2 P v s b x - unnormPayoff2 P v s b (x + ε) := by
    linarith [heq.1 s (x + ε)]
  rw [h_dn_eq] at h_dn
  rw [h_up_eq] at h_up
  linarith

/-- TP₂ weighted-average monotonicity lemma (Chebyshev/MLRP):
    for any nonempty S ⊆ Fin m, any s1 < s2, and any strictly increasing f,
    (∑_{t∈S} p(s1,t)) * (∑_{t∈S} p(s2,t) f(t)) ≥ (∑_{t∈S} p(s2,t)) * (∑_{t∈S} p(s1,t) f(t)). -/
lemma tp2_weighted_avg_mono {m : ℕ} (P : SymAffPrior m) (S : Finset (Fin m))
    (s1 s2 : Fin m) (hs : s1 < s2) (f : Fin m → ℚ)
    (hf : ∀ u t : Fin m, u < t → f u < f t) :
    (∑ t ∈ S, P.p s2 t) * (∑ t ∈ S, P.p s1 t * f t) ≤
    (∑ t ∈ S, P.p s1 t) * (∑ t ∈ S, P.p s2 t * f t) := by
  have hdiff :
      2 * ((∑ u ∈ S, P.p s1 u) * (∑ t ∈ S, P.p s2 t * f t) -
           (∑ u ∈ S, P.p s2 u) * (∑ t ∈ S, P.p s1 t * f t)) =
      ∑ u ∈ S, ∑ t ∈ S,
        (P.p s1 u * P.p s2 t - P.p s1 t * P.p s2 u) * (f t - f u) := by
    have h1 : ∑ u ∈ S, ∑ t ∈ S,
        (P.p s1 u * P.p s2 t - P.p s1 t * P.p s2 u) * (f t - f u) =
      (∑ u ∈ S, ∑ t ∈ S, P.p s1 u * P.p s2 t * f t) -
      (∑ u ∈ S, ∑ t ∈ S, P.p s1 u * P.p s2 t * f u) -
      (∑ u ∈ S, ∑ t ∈ S, P.p s1 t * P.p s2 u * f t) +
      (∑ u ∈ S, ∑ t ∈ S, P.p s1 t * P.p s2 u * f u) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => by ring
    rw [h1]
    have sA : ∑ u ∈ S, ∑ t ∈ S, P.p s1 u * P.p s2 t * f t =
        (∑ u ∈ S, P.p s1 u) * (∑ t ∈ S, P.p s2 t * f t) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have sB : ∑ u ∈ S, ∑ t ∈ S, P.p s1 u * P.p s2 t * f u =
        (∑ t ∈ S, P.p s2 t) * (∑ u ∈ S, P.p s1 u * f u) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    have sC : ∑ u ∈ S, ∑ t ∈ S, P.p s1 t * P.p s2 u * f t =
        (∑ u ∈ S, P.p s2 u) * (∑ t ∈ S, P.p s1 t * f t) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have sD : ∑ u ∈ S, ∑ t ∈ S, P.p s1 t * P.p s2 u * f u =
        (∑ t ∈ S, P.p s1 t) * (∑ u ∈ S, P.p s2 u * f u) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [sA, sB, sC, sD]
    ring
  have hnonneg : 0 ≤ ∑ u ∈ S, ∑ t ∈ S,
      (P.p s1 u * P.p s2 t - P.p s1 t * P.p s2 u) * (f t - f u) := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun t _ => ?_
    rcases lt_trichotomy u t with hlt | rfl | hgt
    · have htp := P.tp2 s1 s2 u t hs hlt
      have hfu := hf u t hlt
      nlinarith
    · simp
    · have htp := P.tp2 s1 s2 t u hs hgt
      have hfu := hf t u hgt
      nlinarith
  linarith

/-- Theorem 1 (General Uniqueness, n = 2, arbitrary m):
    In ANY symmetric pure-strategy BNE of the continuous-bid UP-HRB auction
    with a symmetric affiliated (TP₂) prior and strictly increasing common
    values v, EVERY type MUST bid b(s) = v(s, s). -/
theorem sym_pure_bne_unique_2xm {m : ℕ} (P : SymAffPrior m) (v : Fin m → Fin m → ℚ)
    (hv_inc1 : ∀ s1 s2 t : Fin m, s1 < s2 → v s1 t < v s2 t)
    (hv_inc2 : ∀ s t1 t2 : Fin m, t1 < t2 → v s t1 < v s t2)
    (b : Fin m → ℚ) (heq : IsPureBNE2 P v b b) :
    ∀ s : Fin m, b s = v s s := by
  -- Step 1: No two distinct types can pool at the same bid (b is injective).
  have hinj : ∀ s1 s2 : Fin m, b s1 = b s2 → s1 = s2 := by
    intro s1 s2 hbeq
    by_contra hne
    wlog hlt : s1 < s2 generalizing s1 s2
    · exact this s2 s1 hbeq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    set x := b s1 with hx_def
    set S := Finset.univ.filter (fun t : Fin m => b t = x) with hS_def
    have hj1 : ∑ t ∈ S, P.p s1 t * (v s1 t - x) = 0 :=
      pool_jump_eq_zero P v b heq s1
    have hj2 : ∑ t ∈ S, P.p s2 t * (v s2 t - x) = 0 := by
      have h := pool_jump_eq_zero P v b heq s2
      rwa [← hbeq] at h
    have hsum1 : ∑ t ∈ S, P.p s1 t * v s1 t = x * ∑ t ∈ S, P.p s1 t := by
      have : ∑ t ∈ S, P.p s1 t * (v s1 t - x) =
          (∑ t ∈ S, P.p s1 t * v s1 t) - x * ∑ t ∈ S, P.p s1 t := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      linarith
    have hsum2 : ∑ t ∈ S, P.p s2 t * v s2 t = x * ∑ t ∈ S, P.p s2 t := by
      have : ∑ t ∈ S, P.p s2 t * (v s2 t - x) =
          (∑ t ∈ S, P.p s2 t * v s2 t) - x * ∑ t ∈ S, P.p s2 t := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      linarith
    have hs1_mem : s1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s1, rfl⟩
    have hw1_pos : 0 < ∑ t ∈ S, P.p s1 t :=
      Finset.sum_pos (fun t _ => P.pos s1 t) ⟨s1, hs1_mem⟩
    have hw2_pos : 0 < ∑ t ∈ S, P.p s2 t :=
      Finset.sum_pos (fun t _ => P.pos s2 t) ⟨s1, hs1_mem⟩
    have hstrict_v : ∑ t ∈ S, P.p s1 t * v s1 t < ∑ t ∈ S, P.p s1 t * v s2 t := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro t _
        exact mul_le_mul_of_nonneg_left (le_of_lt (hv_inc1 s1 s2 t hlt)) (le_of_lt (P.pos s1 t))
      · exact ⟨s1, hs1_mem, mul_lt_mul_of_pos_left (hv_inc1 s1 s2 s1 hlt) (P.pos s1 s1)⟩
    have htp2 := tp2_weighted_avg_mono P S s1 s2 hlt (fun t => v s2 t) (hv_inc2 s2)
    have hstep1 : (∑ t ∈ S, P.p s2 t) * (∑ t ∈ S, P.p s1 t * v s1 t) <
        (∑ t ∈ S, P.p s2 t) * (∑ t ∈ S, P.p s1 t * v s2 t) :=
      mul_lt_mul_of_pos_left hstrict_v hw2_pos
    rw [hsum1] at hstep1
    rw [hsum2] at htp2
    linarith
  -- Step 2: Every pool is a singleton {s}, so P.p s s * (v s s - b s) = 0.
  intro s
  have hsing : Finset.univ.filter (fun t : Fin m => b t = b s) = {s} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hinj t s h, fun h => h ▸ rfl⟩
  have hj := pool_jump_eq_zero P v b heq s
  rw [hsing, Finset.sum_singleton] at hj
  have hp_pos : 0 < P.p s s := P.pos s s
  have hzero : v s s - b s = 0 := by
    rcases mul_eq_zero.mp hj with h | h
    · linarith
    · exact h
  linarith

/-- Theorem 1 (Existence, n = 2, arbitrary m):
    b*(s) = v(s, s) is ALWAYS an exact symmetric pure-strategy BNE in continuous-bid UP-HRB. -/
theorem sym_pure_bne_exists_2xm {m : ℕ} (P : SymAffPrior m) (v : Fin m → Fin m → ℚ)
    (hv_inc1 : ∀ s1 s2 t : Fin m, s1 < s2 → v s1 t < v s2 t)
    (hv_inc2 : ∀ s t1 t2 : Fin m, t1 < t2 → v s t1 < v s t2) :
    IsPureBNE2 P v (fun s => v s s) (fun s => v s s) := by
  have hbr : ∀ s : Fin m, ∀ alt : ℚ,
      unnormPayoff2 P v s (fun t => v t t) alt ≤
      unnormPayoff2 P v s (fun t => v t t) (v s s) := by
    intro s alt
    unfold unnormPayoff2
    refine Finset.sum_le_sum fun t _ => ?_
    have hp : 0 ≤ P.p s t := le_of_lt (P.pos s t)
    rcases lt_trichotomy t s with hlt | rfl | hgt
    · -- t < s: v s t - v t t > 0, and winProb (v s s) (v t t) = 1 ≥ winProb alt (v t t)
      have hv_pos : 0 ≤ v s t - v t t := by
        linarith [hv_inc1 t s t hlt]
      have hbt : v t t < v s s := lt_trans (hv_inc2 t t s hlt) (hv_inc1 t s t hlt |> fun _ => by
        exact hv_inc1 t s s hlt)
      rw [winProb_eq_one_of_gt hbt]
      have hw : winProb alt (v t t) ≤ 1 := winProb_le_one alt (v t t)
      dsimp only
      have h1 : P.p s t * winProb alt (v t t) ≤ P.p s t * 1 :=
        mul_le_mul_of_nonneg_left hw hp
      exact mul_le_mul_of_nonneg_right h1 hv_pos
    · -- t = s: payoff term is identically 0
      ring_nf; rfl
    · -- s < t: v s t - v t t < 0, and winProb (v s s) (v t t) = 0 ≤ winProb alt (v t t)
      have hv_neg : v s t - v t t ≤ 0 := by
        linarith [hv_inc1 s t t hgt]
      have hbt : v s s < v t t := lt_trans (hv_inc2 s s t hgt) (hv_inc1 s t t hgt)
      rw [winProb_eq_zero_of_lt hbt]
      have hw : 0 ≤ winProb alt (v t t) := winProb_nonneg alt (v t t)
      dsimp only
      have h1 : 0 ≤ P.p s t * winProb alt (v t t) := mul_nonneg hp hw
      rw [mul_zero, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h1 hv_neg
  exact ⟨hbr, hbr⟩

/-! ### Concrete strictly TP₂ 3×3 prior and instantiated uniqueness theorem -/

/-- Exact symmetric 3×3 strictly TP₂ prior (de Finetti mixture of (1/10, 1/5, 7/10)
    and (7/10, 1/5, 1/10) with equal weights 1/2):
      [ 1/4,   2/25,  7/100 ]
      [ 2/25,  1/25,  2/25  ]
      [ 7/100, 2/25,  1/4   ] -/
def exMat3x3 : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 1 / 4
  | 0, 1 => 2 / 25
  | 0, 2 => 7 / 100
  | 1, 0 => 2 / 25
  | 1, 1 => 1 / 25
  | 1, 2 => 2 / 25
  | 2, 0 => 7 / 100
  | 2, 1 => 2 / 25
  | 2, 2 => 1 / 4

def exPrior3x3 : SymAffPrior 3 where
  p := exMat3x3
  pos := by intro s t; fin_cases s <;> fin_cases t <;> norm_num [exMat3x3]
  sym := by intro s t; fin_cases s <;> fin_cases t <;> norm_num [exMat3x3]
  sum_one := by
    simp [Fin.sum_univ_three, exMat3x3]
    norm_num
  tp2 := by
    intro s1 s2 t1 t2 hs ht
    fin_cases s1 <;> fin_cases s2 <;> fin_cases t1 <;> fin_cases t2 <;>
      first | contradiction | norm_num [exMat3x3]

theorem exPrior3x3_strictly_tp2 : exPrior3x3.StrictlyTP2 := by
  intro s1 s2 t1 t2 hs ht
  fin_cases s1 <;> fin_cases s2 <;> fin_cases t1 <;> fin_cases t2 <;>
    first | contradiction | norm_num [exPrior3x3, exMat3x3]

/-- Concrete additive common values for n = 2, m = 3: v(s, t) = 1 + 2*(s + t).
    Diagonal: v(0,0) = 1, v(1,1) = 5, v(2,2) = 9. -/
def exVal3 (s t : Fin 3) : ℚ :=
  1 + 2 * ((s.val : ℚ) + (t.val : ℚ))

/-- Instantiated n = 2, m = 3 uniqueness theorem for continuous-bid symmetric pure BNE. -/
theorem sym_pure_bne_unique_2x3 (P : SymAffPrior 3) (v : Fin 3 → Fin 3 → ℚ)
    (hv_inc1 : ∀ s1 s2 t : Fin 3, s1 < s2 → v s1 t < v s2 t)
    (hv_inc2 : ∀ s t1 t2 : Fin 3, t1 < t2 → v s t1 < v s t2)
    (b : Fin 3 → ℚ) (heq : IsPureBNE2 P v b b) :
    b 0 = v 0 0 ∧ b 1 = v 1 1 ∧ b 2 = v 2 2 := by
  have h := sym_pure_bne_unique_2xm P v hv_inc1 hv_inc2 b heq
  exact ⟨h 0, h 1, h 2⟩

def mkStrat3 (x0 x1 x2 : ℚ) : Fin 3 → ℚ
  | 0 => x0
  | 1 => x1
  | 2 => x2

/-- Concrete asymmetric tie-free pure-strategy BNE for n = 2, m = 3:
    b1 = (1, 6, 8), b2 = (2, 4, 9) under `exPrior3x3` and `exVal3`. -/
theorem ex_2x3_asym_bne :
    IsPureBNE2 exPrior3x3 exVal3 (mkStrat3 1 6 8) (mkStrat3 2 4 9) := by
  constructor
  · intro s alt
    fin_cases s
    · simp only [unnormPayoff2, Fin.sum_univ_three, exPrior3x3, exMat3x3, exVal3, mkStrat3]
      rw [winProb_eq_zero_of_lt (by norm_num : (1:ℚ) < 2),
          winProb_eq_zero_of_lt (by norm_num : (1:ℚ) < 4),
          winProb_eq_zero_of_lt (by norm_num : (1:ℚ) < 9)]
      have h0 := winProb_nonneg alt 2
      have h1 := winProb_nonneg alt 4
      have h2 := winProb_nonneg alt 9
      norm_num; nlinarith
    · simp only [unnormPayoff2, Fin.sum_univ_three, exPrior3x3, exMat3x3, exVal3, mkStrat3]
      rw [winProb_eq_one_of_gt (by norm_num : (2:ℚ) < 6),
          winProb_eq_one_of_gt (by norm_num : (4:ℚ) < 6),
          winProb_eq_zero_of_lt (by norm_num : (6:ℚ) < 9)]
      have h0 := winProb_le_one alt 2
      have h1 := winProb_le_one alt 4
      have h2 := winProb_nonneg alt 9
      norm_num; nlinarith
    · simp only [unnormPayoff2, Fin.sum_univ_three, exPrior3x3, exMat3x3, exVal3, mkStrat3]
      rw [winProb_eq_one_of_gt (by norm_num : (2:ℚ) < 8),
          winProb_eq_one_of_gt (by norm_num : (4:ℚ) < 8),
          winProb_eq_zero_of_lt (by norm_num : (8:ℚ) < 9)]
      have h0 := winProb_le_one alt 2
      have h1 := winProb_le_one alt 4
      have h2 := winProb_nonneg alt 9
      norm_num; nlinarith
  · intro s alt
    fin_cases s
    · simp only [unnormPayoff2, Fin.sum_univ_three, exPrior3x3, exMat3x3, exVal3, mkStrat3]
      rw [winProb_eq_one_of_gt (by norm_num : (1:ℚ) < 2),
          winProb_eq_zero_of_lt (by norm_num : (2:ℚ) < 6),
          winProb_eq_zero_of_lt (by norm_num : (2:ℚ) < 8)]
      have h0 := winProb_le_one alt 1
      have h1 := winProb_nonneg alt 6
      have h2 := winProb_nonneg alt 8
      norm_num; nlinarith
    · simp only [unnormPayoff2, Fin.sum_univ_three, exPrior3x3, exMat3x3, exVal3, mkStrat3]
      rw [winProb_eq_one_of_gt (by norm_num : (1:ℚ) < 4),
          winProb_eq_zero_of_lt (by norm_num : (4:ℚ) < 6),
          winProb_eq_zero_of_lt (by norm_num : (4:ℚ) < 8)]
      have h0 := winProb_le_one alt 1
      have h1 := winProb_nonneg alt 6
      have h2 := winProb_nonneg alt 8
      norm_num; nlinarith
    · simp only [unnormPayoff2, Fin.sum_univ_three, exPrior3x3, exMat3x3, exVal3, mkStrat3]
      rw [winProb_eq_one_of_gt (by norm_num : (1:ℚ) < 9),
          winProb_eq_one_of_gt (by norm_num : (6:ℚ) < 9),
          winProb_eq_one_of_gt (by norm_num : (8:ℚ) < 9)]
      have h0 := winProb_le_one alt 1
      have h1 := winProb_le_one alt 6
      have h2 := winProb_le_one alt 8
      norm_num; nlinarith

theorem ex_2x3_two_distinct_bnes :
    IsPureBNE2 exPrior3x3 exVal3 (mkStrat3 1 5 9) (mkStrat3 1 5 9) ∧
    IsPureBNE2 exPrior3x3 exVal3 (mkStrat3 1 6 8) (mkStrat3 2 4 9) ∧
    (mkStrat3 1 5 9 ≠ mkStrat3 1 6 8) := by
  refine ⟨?_, ex_2x3_asym_bne, ?_⟩
  · have h := sym_pure_bne_exists_2xm exPrior3x3 exVal3
      (fun s1 s2 t hs => by simp only [exVal3]; exact_mod_cast (by omega : 1 + 2 * (s1.val + t.val) < 1 + 2 * (s2.val + t.val)))
      (fun s t1 t2 ht => by simp only [exVal3]; exact_mod_cast (by omega : 1 + 2 * (s.val + t1.val) < 1 + 2 * (s.val + t2.val)))
    have hdiag : (fun s : Fin 3 => exVal3 s s) = mkStrat3 1 5 9 := by
      funext s; fin_cases s <;> norm_num [exVal3, mkStrat3]
    rwa [hdiag] at h
  · intro h
    have := congrFun h 1
    norm_num [mkStrat3] at this

/-! ## Part 2: n = 3 bidders, m = 2 signals, Q ∈ {1, 2} — Continuum of symmetric pure BNEs! -/

/-- Exact UP-HRB outcome payoff for bidder i with single-unit demand against two
    opponent bids y1, y2, supply Q ∈ {1, 2}, and uniform random tie-breaking. -/
def upHrbPayoff3 (bid y1 y2 val : ℚ) (q : Fin 2) : ℚ :=
  let hi := max y1 y2
  let lo := min y1 y2
  if q = 0 then
    -- Q = 1: price is the 2nd highest bid overall (= hi when winning!)
    if bid < hi then 0
    else if bid = hi then
      (if y1 = y2 then (1 / 3 : ℚ) else (1 / 2 : ℚ)) * (val - hi)
    else val - hi
  else
    -- Q = 2: price is the 3rd highest bid overall (= lo when winning!)
    if bid < lo then 0
    else if bid = lo then
      (if y1 = y2 then (2 / 3 : ℚ) else (1 / 2 : ℚ)) * (val - lo)
    else val - lo

/-- De Finetti mixture prior on {0,1}³:
    (1/2)·Bern(4/5)³ + (1/2)·Bern(1/5)³.
    Values: p(0,0,0) = p(1,1,1) = 13/50, all other 6 profiles = 2/25. -/
def exPrior3b2s (s0 s1 s2 : Fin 2) : ℚ :=
  if s0 = s1 ∧ s1 = s2 then 13 / 50 else 2 / 25

lemma exPrior3b2s_pos (s0 s1 s2 : Fin 2) : 0 < exPrior3b2s s0 s1 s2 := by
  unfold exPrior3b2s; split_ifs <;> norm_num

lemma exPrior3b2s_sum_one :
    ∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2, exPrior3b2s s0 s1 s2 = 1 := by
  simp [Fin.sum_univ_two, exPrior3b2s]; norm_num

/-- Strict affiliation for ALL incomparable pairs x, y ∈ {0,1}³. -/
theorem exPrior3b2s_strictly_affiliated :
    ∀ x0 x1 x2 y0 y1 y2 : Fin 2,
      ¬(x0 ≤ y0 ∧ x1 ≤ y1 ∧ x2 ≤ y2) →
      ¬(y0 ≤ x0 ∧ y1 ≤ x1 ∧ y2 ≤ x2) →
      exPrior3b2s x0 x1 x2 * exPrior3b2s y0 y1 y2 <
      exPrior3b2s (max x0 y0) (max x1 y1) (max x2 y2) *
      exPrior3b2s (min x0 y0) (min x1 y1) (min x2 y2) := by
  intro x0 x1 x2 y0 y1 y2 h1 h2
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
  fin_cases y0 <;> fin_cases y1 <;> fin_cases y2 <;>
    simp_all [exPrior3b2s] <;> norm_num

/-- Symmetric common value v(s0, s1, s2) = 1 + 2·max(0, s0+s1+s2 − 1):
    v(0,0,0) = 1, v(0,0,1) = 1, v(0,1,1) = 3, v(1,1,1) = 5. -/
def exVal3b2s (s0 s1 s2 : Fin 2) : ℚ :=
  let k := s0.val + s1.val + s2.val
  if k ≤ 1 then 1 else if k = 2 then 3 else 5

def mkStrat2 (b0 b1 : ℚ) : Fin 2 → ℚ
  | 0 => b0
  | 1 => b1

/-- Unnormalized interim expected payoff for bidder 0 with signal s against
    symmetric opponent strategy b, supply P(Q=1) = r, P(Q=2) = 1 − r. -/
def unnormPayoff3 (p : Fin 2 → Fin 2 → Fin 2 → ℚ)
    (v : Fin 2 → Fin 2 → Fin 2 → ℚ) (r : ℚ)
    (s : Fin 2) (b : Fin 2 → ℚ) (bid : ℚ) : ℚ :=
  ∑ s1 : Fin 2, ∑ s2 : Fin 2, p s s1 s2 *
    (r * upHrbPayoff3 bid (b s1) (b s2) (v s s1 s2) 0 +
     (1 - r) * upHrbPayoff3 bid (b s1) (b s2) (v s s1 s2) 1)

/-- Symmetric pure-strategy BNE over ALL continuous (rational) bids for n = 3, m = 2. -/
def IsSymPureBNE3 (p : Fin 2 → Fin 2 → Fin 2 → ℚ)
    (v : Fin 2 → Fin 2 → Fin 2 → ℚ) (r : ℚ) (b : Fin 2 → ℚ) : Prop :=
  ∀ s : Fin 2, ∀ alt : ℚ,
    unnormPayoff3 p v r s b alt ≤ unnormPayoff3 p v r s b (b s)

/-- Helper: elementary upper bounds on `upHrbPayoff3` for every bid `alt : ℚ`. -/
lemma upHrbPayoff3_le_zero_of_val_le {alt y1 y2 val : ℚ} (q : Fin 2)
    (h : if q = 0 then val ≤ max y1 y2 else val ≤ min y1 y2) :
    upHrbPayoff3 alt y1 y2 val q ≤ 0 := by
  unfold upHrbPayoff3
  by_cases hq : q = 0
  · simp only [hq, ite_true] at h ⊢
    split_ifs <;> nlinarith
  · simp only [hq, ite_false] at h ⊢
    split_ifs <;> nlinarith

lemma upHrbPayoff3_le_win_of_le_val {alt y1 y2 val : ℚ} (q : Fin 2)
    (h : if q = 0 then max y1 y2 ≤ val else min y1 y2 ≤ val) :
    upHrbPayoff3 alt y1 y2 val q ≤
      val - (if q = 0 then max y1 y2 else min y1 y2) := by
  unfold upHrbPayoff3
  by_cases hq : q = 0
  · simp only [hq, ite_true] at h ⊢
    split_ifs <;> nlinarith
  · simp only [hq, ite_false] at h ⊢
    split_ifs <;> nlinarith

/-- Theorem 2 (Exact Continuum of Symmetric Pure-Strategy BNEs for n = 3, m = 2!):
    Under the strictly affiliated prior `exPrior3b2s`, symmetric common values
    `exVal3b2s` (taking values 1, 1, 3, 5), and supply probability r = P(Q=1) = 1/4,
    EVERY strategy b = (1, b₁) with 361/77 ≤ b₁ ≤ 491/103 is an EXACT continuous-bid
    symmetric pure-strategy BNE over ALL alt : ℚ! -/
theorem ex_n3_m2_sym_bne_continuum (b1 : ℚ)
    (hlo : 361 / 77 ≤ b1) (hhi : b1 ≤ 491 / 103) :
    IsSymPureBNE3 exPrior3b2s exVal3b2s (1 / 4 : ℚ) (mkStrat2 1 b1) := by
  have hb1_gt3 : 3 < b1 := by linarith
  have hb1_lt5 : b1 < 5 := by linarith
  have hb1_gt1 : 1 < b1 := by linarith
  have hmax_1b : max (1 : ℚ) b1 = b1 := max_eq_right (le_of_lt hb1_gt1)
  have hmax_b1 : max b1 (1 : ℚ) = b1 := max_eq_left (le_of_lt hb1_gt1)
  have hmin_1b : min (1 : ℚ) b1 = 1 := min_eq_left (le_of_lt hb1_gt1)
  have hmin_b1 : min b1 (1 : ℚ) = 1 := min_eq_right (le_of_lt hb1_gt1)
  intro s alt
  fin_cases s
  · -- Type 0 bidding 1: gets 0, and every alternative alt gives ≤ 0!
    change unnormPayoff3 exPrior3b2s exVal3b2s (1 / 4 : ℚ) 0 (mkStrat2 1 b1) alt ≤
      unnormPayoff3 exPrior3b2s exVal3b2s (1 / 4 : ℚ) 0 (mkStrat2 1 b1) 1
    have hcur : unnormPayoff3 exPrior3b2s exVal3b2s (1 / 4 : ℚ) 0 (mkStrat2 1 b1) 1 = 0 := by
      simp [unnormPayoff3, Fin.sum_univ_two, exPrior3b2s, exVal3b2s, mkStrat2,
            upHrbPayoff3, hmin_1b, hmin_b1, hb1_gt1, ne_of_lt hb1_gt1,
            ne_of_gt hb1_gt1]
    rw [hcur]
    simp only [unnormPayoff3, Fin.sum_univ_two, exPrior3b2s, exVal3b2s, mkStrat2]
    have h00_0 : upHrbPayoff3 alt 1 1 1 0 ≤ 0 :=
      upHrbPayoff3_le_zero_of_val_le 0 (by simp)
    have h00_1 : upHrbPayoff3 alt 1 1 1 1 ≤ 0 :=
      upHrbPayoff3_le_zero_of_val_le 1 (by simp)
    have h01_0 : upHrbPayoff3 alt 1 b1 1 0 ≤ 0 :=
      upHrbPayoff3_le_zero_of_val_le 0 (by simp [hmax_1b]; linarith)
    have h01_1 : upHrbPayoff3 alt 1 b1 1 1 ≤ 0 :=
      upHrbPayoff3_le_zero_of_val_le 1 (by simp [hmin_1b])
    have h10_0 : upHrbPayoff3 alt b1 1 1 0 ≤ 0 :=
      upHrbPayoff3_le_zero_of_val_le 0 (by simp [hmax_b1]; linarith)
    have h10_1 : upHrbPayoff3 alt b1 1 1 1 ≤ 0 :=
      upHrbPayoff3_le_zero_of_val_le 1 (by simp [hmin_b1])
    have h11_0 : upHrbPayoff3 alt b1 b1 3 0 ≤ 0 :=
      upHrbPayoff3_le_zero_of_val_le 0 (by simp; linarith)
    have h11_1 : upHrbPayoff3 alt b1 b1 3 1 ≤ 0 :=
      upHrbPayoff3_le_zero_of_val_le 1 (by simp; linarith)
    norm_num
    linarith
  · -- Type 1 bidding b1 ∈ [361/77, 491/103]: case split on alt relative to b1
    change unnormPayoff3 exPrior3b2s exVal3b2s (1 / 4 : ℚ) 1 (mkStrat2 1 b1) alt ≤
      unnormPayoff3 exPrior3b2s exVal3b2s (1 / 4 : ℚ) 1 (mkStrat2 1 b1) b1
    simp only [unnormPayoff3, Fin.sum_univ_two, exPrior3b2s, exVal3b2s, mkStrat2]
    norm_num
    rcases lt_trichotomy alt b1 with halt_lt | rfl | halt_gt
    · -- alt < b1
      have h00_0 : upHrbPayoff3 alt 1 1 1 0 ≤ 0 := upHrbPayoff3_le_zero_of_val_le 0 (by simp)
      have h00_1 : upHrbPayoff3 alt 1 1 1 1 ≤ 0 := upHrbPayoff3_le_zero_of_val_le 1 (by simp)
      have h01_1 : upHrbPayoff3 alt 1 b1 3 1 ≤ 2 := by
        have h := upHrbPayoff3_le_win_of_le_val (alt := alt) (y1 := 1) (y2 := b1) (val := 3) 1
          (by simp [hmin_1b])
        simp [hmin_1b] at h; linarith
      have h10_1 : upHrbPayoff3 alt b1 1 3 1 ≤ 2 := by
        have h := upHrbPayoff3_le_win_of_le_val (alt := alt) (y1 := b1) (y2 := 1) (val := 3) 1
          (by simp [hmin_b1])
        simp [hmin_b1] at h; linarith
      have h01_0_alt : upHrbPayoff3 alt 1 b1 3 0 = 0 := by
        simp [upHrbPayoff3, hmax_1b, halt_lt]
      have h10_0_alt : upHrbPayoff3 alt b1 1 3 0 = 0 := by
        simp [upHrbPayoff3, hmax_b1, halt_lt]
      have h11_0_alt : upHrbPayoff3 alt b1 b1 5 0 = 0 := by
        simp [upHrbPayoff3, halt_lt]
      have h11_1_alt : upHrbPayoff3 alt b1 b1 5 1 = 0 := by
        simp [upHrbPayoff3, halt_lt]
      have h00_0_cur : upHrbPayoff3 b1 1 1 1 0 = 0 := by
        simp [upHrbPayoff3, not_lt.mpr (le_of_lt hb1_gt1), ne_of_gt hb1_gt1]
      have h00_1_cur : upHrbPayoff3 b1 1 1 1 1 = 0 := by
        simp [upHrbPayoff3, not_lt.mpr (le_of_lt hb1_gt1), ne_of_gt hb1_gt1]
      have h01_0_cur : upHrbPayoff3 b1 1 b1 3 0 = (1 / 2 : ℚ) * (3 - b1) := by
        simp [upHrbPayoff3, hmax_1b, ne_of_lt hb1_gt1]
      have h10_0_cur : upHrbPayoff3 b1 b1 1 3 0 = (1 / 2 : ℚ) * (3 - b1) := by
        simp [upHrbPayoff3, hmax_b1, ne_of_gt hb1_gt1]
      have h01_1_cur : upHrbPayoff3 b1 1 b1 3 1 = 2 := by
        simp [upHrbPayoff3, hmin_1b, not_lt.mpr (le_of_lt hb1_gt1), ne_of_gt hb1_gt1]; norm_num
      have h10_1_cur : upHrbPayoff3 b1 b1 1 3 1 = 2 := by
        simp [upHrbPayoff3, hmin_b1, not_lt.mpr (le_of_lt hb1_gt1), ne_of_gt hb1_gt1]; norm_num
      have h11_0_cur : upHrbPayoff3 b1 b1 b1 5 0 = (1 / 3 : ℚ) * (5 - b1) := by
        simp [upHrbPayoff3]
      have h11_1_cur : upHrbPayoff3 b1 b1 b1 5 1 = (2 / 3 : ℚ) * (5 - b1) := by
        simp [upHrbPayoff3]
      rw [h01_0_alt, h10_0_alt, h11_0_alt, h11_1_alt,
          h00_0_cur, h00_1_cur, h01_0_cur, h10_0_cur, h01_1_cur, h10_1_cur, h11_0_cur, h11_1_cur]
      norm_num
      linarith
    · -- alt = b1
      exact le_rfl
    · -- alt > b1
      have h00_0 : upHrbPayoff3 alt 1 1 1 0 ≤ 0 := upHrbPayoff3_le_zero_of_val_le 0 (by simp)
      have h00_1 : upHrbPayoff3 alt 1 1 1 1 ≤ 0 := upHrbPayoff3_le_zero_of_val_le 1 (by simp)
      have h01_1 : upHrbPayoff3 alt 1 b1 3 1 ≤ 2 := by
        have h := upHrbPayoff3_le_win_of_le_val (alt := alt) (y1 := 1) (y2 := b1) (val := 3) 1
          (by simp [hmin_1b])
        simp [hmin_1b] at h; linarith
      have h10_1 : upHrbPayoff3 alt b1 1 3 1 ≤ 2 := by
        have h := upHrbPayoff3_le_win_of_le_val (alt := alt) (y1 := b1) (y2 := 1) (val := 3) 1
          (by simp [hmin_b1])
        simp [hmin_b1] at h; linarith
      have h01_0_alt : upHrbPayoff3 alt 1 b1 3 0 = 3 - b1 := by
        simp [upHrbPayoff3, hmax_1b, not_lt.mpr (le_of_lt halt_gt), ne_of_gt halt_gt]
      have h10_0_alt : upHrbPayoff3 alt b1 1 3 0 = 3 - b1 := by
        simp [upHrbPayoff3, hmax_b1, not_lt.mpr (le_of_lt halt_gt), ne_of_gt halt_gt]
      have h11_0_alt : upHrbPayoff3 alt b1 b1 5 0 = 5 - b1 := by
        simp [upHrbPayoff3, not_lt.mpr (le_of_lt halt_gt), ne_of_gt halt_gt]
      have h11_1_alt : upHrbPayoff3 alt b1 b1 5 1 = 5 - b1 := by
        simp [upHrbPayoff3, not_lt.mpr (le_of_lt halt_gt), ne_of_gt halt_gt]
      have h00_0_cur : upHrbPayoff3 b1 1 1 1 0 = 0 := by
        simp [upHrbPayoff3, not_lt.mpr (le_of_lt hb1_gt1), ne_of_gt hb1_gt1]
      have h00_1_cur : upHrbPayoff3 b1 1 1 1 1 = 0 := by
        simp [upHrbPayoff3, not_lt.mpr (le_of_lt hb1_gt1), ne_of_gt hb1_gt1]
      have h01_0_cur : upHrbPayoff3 b1 1 b1 3 0 = (1 / 2 : ℚ) * (3 - b1) := by
        simp [upHrbPayoff3, hmax_1b, ne_of_lt hb1_gt1]
      have h10_0_cur : upHrbPayoff3 b1 b1 1 3 0 = (1 / 2 : ℚ) * (3 - b1) := by
        simp [upHrbPayoff3, hmax_b1, ne_of_gt hb1_gt1]
      have h01_1_cur : upHrbPayoff3 b1 1 b1 3 1 = 2 := by
        simp [upHrbPayoff3, hmin_1b, not_lt.mpr (le_of_lt hb1_gt1), ne_of_gt hb1_gt1]; norm_num
      have h10_1_cur : upHrbPayoff3 b1 b1 1 3 1 = 2 := by
        simp [upHrbPayoff3, hmin_b1, not_lt.mpr (le_of_lt hb1_gt1), ne_of_gt hb1_gt1]; norm_num
      have h11_0_cur : upHrbPayoff3 b1 b1 b1 5 0 = (1 / 3 : ℚ) * (5 - b1) := by
        simp [upHrbPayoff3]
      have h11_1_cur : upHrbPayoff3 b1 b1 b1 5 1 = (2 / 3 : ℚ) * (5 - b1) := by
        simp [upHrbPayoff3]
      rw [h01_0_alt, h10_0_alt, h11_0_alt, h11_1_alt,
          h00_0_cur, h00_1_cur, h01_0_cur, h10_0_cur, h01_1_cur, h10_1_cur, h11_0_cur, h11_1_cur]
      norm_num
      linarith

/-- Concrete witness pair of TWO DISTINCT continuous-bid symmetric pure-strategy BNEs
    under the exact same strictly affiliated prior, common values, and supply distribution:
      b_A = (1, 47/10)  and  b_B = (1, 19/4). -/
theorem ex_n3_m2_two_distinct_sym_bnes :
    IsSymPureBNE3 exPrior3b2s exVal3b2s (1 / 4 : ℚ) (mkStrat2 1 (47 / 10)) ∧
    IsSymPureBNE3 exPrior3b2s exVal3b2s (1 / 4 : ℚ) (mkStrat2 1 (19 / 4)) ∧
    (mkStrat2 1 (47 / 10) ≠ mkStrat2 1 (19 / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ex_n3_m2_sym_bne_continuum (47 / 10) (by norm_num) (by norm_num)
  · exact ex_n3_m2_sym_bne_continuum (19 / 4) (by norm_num) (by norm_num)
  · intro h
    have := congrFun h 1
    norm_num [mkStrat2] at this

/-! ## Part 3: Sharp threshold at r = 1/2 for n = 3, m = 2 strictly increasing values -/

/-- For r > 1/2 and ANY strictly positive symmetric prior with v(1,0,1) = v(1,1,0) < v(1,1,1),
    NO strictly increasing symmetric pure-strategy BNE (b0 < b1) exists in continuous-bid
    UP-HRB because 3-way tie-breaking weights strictly jump UP from (2-r)/3 to (1+r)/3. -/
theorem n3_m2_no_inc_sym_bne_of_r_gt_half
    (p : Fin 2 → Fin 2 → Fin 2 → ℚ)
    (v : Fin 2 → Fin 2 → Fin 2 → ℚ)
    (hp_pos : ∀ s0 s1 s2, 0 < p s0 s1 s2)
    (hp_sym1 : p 1 0 1 = p 1 1 0)
    (hv_sym1 : v 1 0 1 = v 1 1 0)
    (hv_inc : v 1 0 1 < v 1 1 1)
    (r : ℚ) (hr_pos : 0 < r) (hr_gt : (1 / 2 : ℚ) < r) (hr_le : r ≤ 1)
    (b0 b1 : ℚ) (hinc : b0 < b1)
    (heq : IsSymPureBNE3 p v r (mkStrat2 b0 b1)) : False := by
  set ε : ℚ := (b1 - b0) / 2 with hε_def
  have hε_pos : 0 < ε := by linarith
  have hmax_01 : max b0 b1 = b1 := max_eq_right (le_of_lt hinc)
  have hmax_10 : max b1 b0 = b1 := max_eq_left (le_of_lt hinc)
  have hmin_01 : min b0 b1 = b0 := min_eq_left (le_of_lt hinc)
  have hmin_10 : min b1 b0 = b0 := min_eq_right (le_of_lt hinc)
  have h_dn := heq 1 (b1 - ε)
  have h_up := heq 1 (b1 + ε)
  simp only [unnormPayoff3, Fin.sum_univ_two, mkStrat2] at h_dn h_up
  -- Below b1 (at b1 - ε) vs at b1:
  have h_dn' : 0 ≤ r * p 1 0 1 * (v 1 0 1 - b1) +
      ((2 - r) / 3) * p 1 1 1 * (v 1 1 1 - b1) := by
    have hd := sub_nonneg.mpr h_dn
    have hb0_lt : b0 < b1 - ε := by linarith
    have hlt_b1 : b1 - ε < b1 := by linarith
    simp [upHrbPayoff3, hmax_01, hmax_10, hmin_01, hmin_10, hlt_b1,
          not_lt.mpr (le_of_lt hinc), not_lt.mpr (le_of_lt hb0_lt),
          ne_of_lt hinc, ne_of_gt hinc, ne_of_gt hb0_lt, hp_sym1, hv_sym1] at hd
    rw [hp_sym1, hv_sym1]
    linarith
  -- At b1 vs above b1 (at b1 + ε):
  have h_up' : r * p 1 0 1 * (v 1 0 1 - b1) +
      ((1 + r) / 3) * p 1 1 1 * (v 1 1 1 - b1) ≤ 0 := by
    have hu := sub_nonneg.mpr h_up
    have hb0_lt : b0 < b1 + ε := by linarith
    have hgt_b1 : b1 < b1 + ε := by linarith
    simp [upHrbPayoff3, hmax_01, hmax_10, hmin_01, hmin_10,
          not_lt.mpr (le_of_lt hinc), not_lt.mpr (le_of_lt hb0_lt),
          not_lt.mpr (le_of_lt hgt_b1),
          ne_of_lt hinc, ne_of_gt hinc, ne_of_gt hb0_lt, ne_of_gt hgt_b1,
          hp_sym1, hv_sym1] at hu
    rw [hp_sym1, hv_sym1]
    linarith
  -- Subtracting gives ((2r - 1) / 3) * p(1,1,1) * (v(1,1,1) - b1) ≤ 0 → b1 ≥ v(1,1,1),
  -- contradicting h_dn' because v(1,0,1) - b1 < 0 and v(1,1,1) - b1 ≤ 0!
  have hdiff : ((2 * r - 1) / 3) * p 1 1 1 * (v 1 1 1 - b1) ≤ 0 := by linarith
  have hp111 : 0 < p 1 1 1 := hp_pos 1 1 1
  have hp101 : 0 < p 1 0 1 := hp_pos 1 0 1
  have hc1 : 0 < ((2 * r - 1) / 3) * p 1 1 1 := mul_pos (by linarith) hp111
  have hb1_ge : v 1 1 1 ≤ b1 := by nlinarith
  have hv101_neg : v 1 0 1 - b1 < 0 := by linarith
  have hv111_nonpos : v 1 1 1 - b1 ≤ 0 := by linarith
  have hc2 : 0 < r * p 1 0 1 := mul_pos hr_pos hp101
  have hc3 : 0 < ((2 - r) / 3) * p 1 1 1 := mul_pos (by linarith) hp111
  nlinarith

/-- For r < 1/2 and ANY strictly positive symmetric prior with v(0,0,0) < v(0,0,1) = v(0,1,0),
    NO strictly increasing symmetric pure-strategy BNE (b0 < b1) exists in continuous-bid
    UP-HRB because type 0's 3-way tie-breaking weights strictly jump DOWN from (2-r)/3
    to (1+r)/3 while v(0,0,0) < v(0,0,1). -/
theorem n3_m2_no_inc_sym_bne_of_r_lt_half
    (p : Fin 2 → Fin 2 → Fin 2 → ℚ)
    (v : Fin 2 → Fin 2 → Fin 2 → ℚ)
    (hp_pos : ∀ s0 s1 s2, 0 < p s0 s1 s2)
    (hp_sym0 : p 0 0 1 = p 0 1 0)
    (hv_sym0 : v 0 0 1 = v 0 1 0)
    (hv_inc : v 0 0 0 < v 0 0 1)
    (r : ℚ) (hr_nonneg : 0 ≤ r) (hr_lt : r < (1 / 2 : ℚ))
    (b0 b1 : ℚ) (hinc : b0 < b1)
    (heq : IsSymPureBNE3 p v r (mkStrat2 b0 b1)) : False := by
  set ε : ℚ := (b1 - b0) / 2 with hε_def
  have hε_pos : 0 < ε := by linarith
  have hmax_01 : max b0 b1 = b1 := max_eq_right (le_of_lt hinc)
  have hmax_10 : max b1 b0 = b1 := max_eq_left (le_of_lt hinc)
  have hmin_01 : min b0 b1 = b0 := min_eq_left (le_of_lt hinc)
  have hmin_10 : min b1 b0 = b0 := min_eq_right (le_of_lt hinc)
  have h_dn := heq 0 (b0 - ε)
  have h_up := heq 0 (b0 + ε)
  simp only [unnormPayoff3, Fin.sum_univ_two, mkStrat2] at h_dn h_up
  have h_dn' : 0 ≤ ((2 - r) / 3) * p 0 0 0 * (v 0 0 0 - b0) +
      (1 - r) * p 0 0 1 * (v 0 0 1 - b0) := by
    have hd := sub_nonneg.mpr h_dn
    have hlt_b0 : b0 - ε < b0 := by linarith
    have hlt_b1 : b0 - ε < b1 := by linarith
    simp [upHrbPayoff3, hmax_01, hmax_10, hmin_01, hmin_10, hinc, hlt_b0, hlt_b1,
          ne_of_lt hinc, ne_of_gt hinc, hp_sym0, hv_sym0] at hd
    rw [hp_sym0, hv_sym0]
    linarith
  have h_up' : ((1 + r) / 3) * p 0 0 0 * (v 0 0 0 - b0) +
      (1 - r) * p 0 0 1 * (v 0 0 1 - b0) ≤ 0 := by
    have hu := sub_nonneg.mpr h_up
    have hgt_b0 : b0 < b0 + ε := by linarith
    have hlt_b1 : b0 + ε < b1 := by linarith
    simp [upHrbPayoff3, hmax_01, hmax_10, hmin_01, hmin_10, hinc, hlt_b1,
          not_lt.mpr (le_of_lt hgt_b0),
          ne_of_lt hinc, ne_of_gt hinc, ne_of_gt hgt_b0, hp_sym0, hv_sym0] at hu
    rw [hp_sym0, hv_sym0]
    linarith
  have hdiff : 0 ≤ ((1 - 2 * r) / 3) * p 0 0 0 * (v 0 0 0 - b0) := by linarith
  have hp000 : 0 < p 0 0 0 := hp_pos 0 0 0
  have hp001 : 0 < p 0 0 1 := hp_pos 0 0 1
  have hc1 : 0 < ((1 - 2 * r) / 3) * p 0 0 0 := mul_pos (by linarith) hp000
  have hb0_le : b0 ≤ v 0 0 0 := by nlinarith
  have hv001_pos : 0 < v 0 0 1 - b0 := by linarith
  have hv000_nonneg : 0 ≤ v 0 0 0 - b0 := by linarith
  have hc2 : 0 < ((1 + r) / 3) * p 0 0 0 := mul_pos (by linarith) hp000
  have hc3 : 0 < (1 - r) * p 0 0 1 := mul_pos (by linarith) hp001
  nlinarith

end AffiliatedAuction3x3
