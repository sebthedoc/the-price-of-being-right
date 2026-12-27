import Mathlib

/-!
P. Skowron, "Proportionality degree of multiwinner rules", arXiv:1810.08799v2.

p. 14: "obtaining analytical bounds that accurately estimate the proportionality degree of
Seq-PAV for all values of k [...] We suggest it as an interesting and challenging open question."

Proved here, for every committee size k: ℓ / (4 log 2) - 1 is a k-proportionality guarantee
(Definition 1) of sequential PAV, so d_seqPAV(ℓ, k) ≥ ℓ / (4 log 2) - 1 ≥ 0.36 ℓ - 1.
Lemma 1 (lower bound) is proved inside; nothing is assumed.
-/

namespace SkowronSeqPAV

open Finset

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Thiele score of candidate `c` when the set `E` is already elected; `v T` is the
(weighted) number of ballots approving exactly the set `T`. -/
def score (v : Finset C → ℚ) (E : Finset C) (c : C) : ℚ :=
  ∑ T, if c ∈ T then v T / (1 + ((T ∩ E).card : ℚ)) else 0

/-- The candidates elected before step `k`. -/
def pre {S : ℕ} (L : Fin S → C) (k : Fin S) : Finset C := (Iio k).image L

/-- `L` is a possible outcome (in order) of Thiele's addition method, any tie-breaking. -/
def IsRun {S : ℕ} (v : Finset C → ℚ) (L : Fin S → C) : Prop :=
  Function.Injective L ∧ ∀ k : Fin S, ∀ c ∉ pre L k, score v (pre L k) c ≤ score v (pre L k) (L k)

/-- Totals of the LP (7.32): ballots on `n` candidates such that they are elected in the
order `0, 1, …, n-1`, each with score at least 1. -/
def alphaSet (n : ℕ) : Set ℝ :=
  {t | ∃ x : Finset (Fin n) → ℚ, (∀ T, 0 ≤ x T) ∧ IsRun x id ∧
    (∀ k, 1 ≤ score x (pre id k) k) ∧ t = ((∑ T, x T : ℚ) : ℝ)}

/-- `α_n` of (7.32). -/
noncomputable def alpha (n : ℕ) : ℝ := sInf (alphaSet n)

/-- One voter per candidate is feasible, so the LP is never empty and `α_n ≤ n`. -/
lemma alphaSet_singletons (n : ℕ) : (n : ℝ) ∈ alphaSet n := by
  set x : Finset (Fin n) → ℚ := fun T => ∑ j, if T = {j} then 1 else 0 with hx
  have hsc : ∀ (k c : Fin n), c ∉ Iio k → score x (Iio k) c = 1 := by
    intro k c hc
    unfold score
    have : ∀ T : Finset (Fin n), (if c ∈ T then x T / (1 + ((T ∩ Iio k).card : ℚ)) else 0)
        = if T = {c} then 1 else 0 := by
      intro T
      by_cases hT : T = {c}
      · subst hT
        rw [if_pos (mem_singleton_self c), if_pos rfl, singleton_inter_of_notMem hc]
        have hxc : x {c} = 1 := by simp [hx, singleton_inj, filter_eq]
        rw [hxc]
        simp
      · rw [if_neg hT]
        split
        · rename_i hcT
          have : x T = 0 := by
            refine sum_eq_zero fun j _ => if_neg fun h => hT ?_
            rw [h, mem_singleton] at hcT
            rw [h, hcT]
          rw [this, zero_div]
        · rfl
    rw [sum_congr rfl fun T _ => this T]
    simp
  have hpre : ∀ k : Fin n, pre id k = Iio k := fun k => image_id
  refine ⟨x, fun T => sum_nonneg fun j _ => by split <;> norm_num,
    ⟨Function.injective_id, fun k c hc => ?_⟩, fun k => ?_, ?_⟩
  · rw [hpre] at hc ⊢
    rw [hsc k c hc, id, hsc k k (by simp)]
  · rw [hpre, hsc k k (by simp)]
  · have : ∑ T, x T = (n : ℚ) := by
      simp only [hx]
      rw [sum_comm]
      simp
    rw [this]; norm_cast

/-! ### The dual certificate -/

/-- Harmonic numbers. -/
noncomputable def H (p : ℕ) : ℝ := ∑ j ∈ range p, 1 / ((j : ℝ) + 1)

lemma H_succ (p : ℕ) : H (p + 1) = H p + 1 / ((p : ℝ) + 1) := sum_range_succ _ _

lemma H_sub_le {p m : ℕ} (hpm : p + 1 ≤ m) :
    H m - H (p + 1) ≤ Real.log ((m : ℝ) / ((p : ℝ) + 1)) := by
  induction m, hpm using Nat.le_induction with
  | base =>
    push_cast
    rw [div_self (by positivity), Real.log_one, sub_self]
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h1 := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < ((m : ℝ) + 1) / m by positivity)
    have h2 : 1 - (((m : ℝ) + 1) / m)⁻¹ = 1 / ((m : ℝ) + 1) := by
      field_simp
      ring
    rw [h2] at h1
    have h3 : Real.log (((m + 1 : ℕ) : ℝ) / ((p : ℝ) + 1))
        = Real.log ((m : ℝ) / ((p : ℝ) + 1)) + Real.log (((m : ℝ) + 1) / m) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    rw [H_succ, h3]
    linarith

lemma term_le {p m : ℕ} (hpm : p ≤ m) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    H m - H p - g * (((m : ℝ) - p) / (1 + p)) ≤ - Real.log g := by
  rcases hpm.eq_or_lt with rfl | hlt
  · have := Real.log_nonpos hg.le hg1
    simp only [sub_self, zero_div, mul_zero]
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  set u : ℝ := (m : ℝ) / ((p : ℝ) + 1) with hu
  set r : ℝ := 1 / ((p : ℝ) + 1) with hr
  have hu0 : 0 < u := div_pos hm0 (by positivity)
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    linarith
  have h1 : ((m : ℝ) - p) / (1 + p) = u - 1 + r := by
    rw [hu, hr]
    field_simp
    ring
  have h2 := Real.log_le_sub_one_of_pos (mul_pos hg hu0)
  rw [Real.log_mul hg.ne' hu0.ne'] at h2
  have h3 := H_sub_le (show p + 1 ≤ m by omega)
  rw [← hu, H_succ, ← hr] at h3
  rw [h1]
  nlinarith [mul_nonneg (sub_nonneg.2 hg1) (sub_nonneg.2 hr1)]

lemma abel (p : ℕ → ℕ) (hp : p 0 = 0) (h : ℕ) :
    ∑ k ∈ range h, ((k : ℝ) + 1) * (H (p (k + 1)) - H (p k))
      = h * H (p h) - ∑ k ∈ range h, H (p k) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    push_cast
    ring

lemma sum_log_choose (n h : ℕ) (hh : h ≤ n) :
    ∑ k ∈ range h, Real.log (((n : ℝ) - k) / ((k : ℝ) + 1)) = Real.log (n.choose h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hlt : h < n := by omega
    have hc : (0 : ℝ) < n.choose h := by exact_mod_cast Nat.choose_pos hlt.le
    have hnk : (0 : ℝ) < (n : ℝ) - h := by
      have : (h : ℝ) < n := by exact_mod_cast hlt
      linarith
    have h1 : (n.choose (h + 1) : ℝ) = n.choose h * (((n : ℝ) - h) / ((h : ℝ) + 1)) := by
      have := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq n h)
      push_cast [Nat.cast_sub hlt.le] at this
      field_simp
      linarith
    rw [sum_range_succ, ih hlt.le, h1,
      Real.log_mul hc.ne' (div_pos hnk (by positivity)).ne']

/-- Every single ballot has value at most `log (choose n (n/2)) / n`. `b k` says whether the
ballot contains candidate `k`, and `p k` counts its candidates before `k`. -/
lemma ballot_le (n : ℕ) (hn : 2 ≤ n) (b : ℕ → ℕ) (p : ℕ → ℕ) (hb : ∀ k, b k ≤ 1)
    (hp0 : p 0 = 0) (hps : ∀ k, p (k + 1) = p k + b k) :
    (∑ k ∈ range (n / 2), (((k : ℝ) + 1) / (n * (n - k))) *
        ((n - k) * ((b k : ℝ) / (1 + p k)) - ((p n : ℝ) - p k) / (1 + p k)))
      + ∑ k ∈ Ico (n / 2) n, (((n / 2 : ℕ) : ℝ) / n) * ((b k : ℝ) / (1 + p k)) ≤ Real.log (n.choose (n / 2)) / n := by
  set h := n / 2 with hh
  set m := p n with hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hhn : h ≤ n := by omega
  have hh0 : 0 < h := by omega
  have hmono : Monotone p := monotone_nat_of_le_succ fun k => by rw [hps]; omega
  have hstep : ∀ k, (b k : ℝ) / (1 + p k) = H (p (k + 1)) - H (p k) := by
    intro k
    rw [hps]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hb k) with h0 | h0
    · simp [h0]
    · rw [h0, H_succ]
      push_cast
      ring
  have hsecond : ∑ k ∈ Ico h n, ((h : ℝ) / n) * ((b k : ℝ) / (1 + p k))
      = (h / n) * (H m - H (p h)) := by
    rw [← mul_sum, sum_congr rfl fun k _ => hstep k,
      sum_Ico_sub (fun k => H (p k)) hhn]
  have hfirst : ∑ k ∈ range h, (((k : ℝ) + 1) / (n * (n - k))) *
        ((n - k) * ((b k : ℝ) / (1 + p k)) - ((m : ℝ) - p k) / (1 + p k))
      = (1 / n) * (h * H (p h) - ∑ k ∈ range h, H (p k))
        - (1 / n) * ∑ k ∈ range h, (((k : ℝ) + 1) / (n - k)) * (((m : ℝ) - p k) / (1 + p k)) := by
    rw [← abel p hp0 h, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
    have h1 : (n : ℝ) - k ≠ 0 := by
      intro hc; linarith
    rw [hstep]
    field_simp
  have hsum : ∑ k ∈ range h, (H m - H (p k) - (((k : ℝ) + 1) / (n - k)) *
        (((m : ℝ) - p k) / (1 + p k)))
      ≤ ∑ k ∈ range h, Real.log (((n : ℝ) - k) / ((k : ℝ) + 1)) := by
    refine sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) - k := by
      have : ((2 * k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
      push_cast at this
      linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hnk : (0 : ℝ) < n - k := by linarith
    have hg : (0 : ℝ) < ((k : ℝ) + 1) / (n - k) := div_pos (by positivity) hnk
    have hg1 : ((k : ℝ) + 1) / (n - k) ≤ 1 := (div_le_one hnk).2 hk1
    have hpk : p k ≤ m := hmono (by omega)
    refine le_trans (term_le hpk hg hg1) (le_of_eq ?_)
    rw [← Real.log_inv, inv_div]
  have htot : ∑ k ∈ range h, (H m - H (p k) - (((k : ℝ) + 1) / (n - k)) *
        (((m : ℝ) - p k) / (1 + p k))) ≤ Real.log (n.choose h) :=
    hsum.trans_eq (sum_log_choose n h hhn)
  rw [hfirst, hsecond]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at htot
  have key : (1 / (n : ℝ)) * (h * H (p h) - ∑ k ∈ range h, H (p k))
        - (1 / n) * ∑ k ∈ range h, (((k : ℝ) + 1) / (n - k)) * (((m : ℝ) - p k) / (1 + p k))
        + (h / n) * (H m - H (p h))
      = (h * H m - ∑ k ∈ range h, H (p k)
          - ∑ k ∈ range h, (((k : ℝ) + 1) / (n - k)) * (((m : ℝ) - p k) / (1 + p k))) / n := by
    ring
  rw [key]
  exact div_le_div_of_nonneg_right htot hn0.le

/-! ### The lower bound -/

theorem le_of_mem {n : ℕ} {t : ℝ} (ht : t ∈ alphaSet n) : (n : ℝ) / (4 * Real.log 2) ≤ t := by
  obtain ⟨x, hx0, hrun, h1, rfl⟩ := ht
  have hpre : ∀ k : Fin n, pre id k = Iio k := fun k => image_id
  have hxr : ∀ T, (0 : ℝ) ≤ x T := fun T => by exact_mod_cast hx0 T
  rw [Rat.cast_sum]
  -- the scores, over ℝ
  have hsc : ∀ (E : Finset (Fin n)) (c : Fin n),
      ((score x E c : ℚ) : ℝ) = ∑ T, (x T : ℝ) * (if c ∈ T then 1 / (1 + ((T ∩ E).card : ℝ)) else 0) := by
    intro E c
    unfold score
    rw [Rat.cast_sum]
    refine sum_congr rfl fun T _ => ?_
    split
    · push_cast; ring
    · simp
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hc1 : (1 : ℝ) / (4 * Real.log 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.log_two_gt_d9]
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [Nat.cast_zero, zero_div]
      exact sum_nonneg fun T _ => hxr T
    · have h := h1 0
      have h' : (1 : ℝ) ≤ ((score x (pre id 0) 0 : ℚ) : ℝ) := by exact_mod_cast h
      rw [hsc] at h'
      have : ∑ T, (x T : ℝ) * (if (0 : Fin 1) ∈ T then 1 / (1 + ((T ∩ pre id 0).card : ℝ)) else 0)
          ≤ ∑ T, (x T : ℝ) := by
        refine sum_le_sum fun T _ => mul_le_of_le_one_right (hxr T) ?_
        split
        · rw [div_le_one (by positivity)]
          exact le_add_of_nonneg_right (Nat.cast_nonneg _)
        · exact zero_le_one
      rw [Nat.cast_one]
      linarith
  set h := n / 2 with hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- membership indicators and prefix counts
  set b : Finset (Fin n) → ℕ → ℕ := fun T k =>
    if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ T then 1 else 0) else 0 with hbdef
  set p : Finset (Fin n) → ℕ → ℕ := fun T j => ∑ k ∈ range j, b T k with hpdef
  have hcount : ∀ T (k : Fin n), (T ∩ Iio k).card = p T k.val := by
    intro T k
    have : ∀ j, j ≤ n → p T j = (T.filter fun c => c.val < j).card := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [filter_false_of_mem fun c _ => Nat.not_lt_zero c.val, card_empty]
        exact sum_range_zero _
      | succ j ih =>
        intro hj
        have hj' : j < n := by omega
        have hsplit : (T.filter fun c => c.val < j + 1)
            = (T.filter fun c => c.val < j) ∪ (T.filter fun c => c = ⟨j, hj'⟩) := by
          rw [← filter_or]
          refine filter_congr fun c _ => ?_
          rw [Fin.ext_iff]
          dsimp only
          omega
        have hdis : Disjoint (T.filter fun c => c.val < j) (T.filter fun c => c = ⟨j, hj'⟩) := by
          refine disjoint_filter.2 fun c _ hc hcj => ?_
          subst hcj
          exact lt_irrefl j hc
        have hbj : b T j = (T.filter fun c => c = ⟨j, hj'⟩).card := by
          simp only [hbdef, dif_pos hj', filter_eq']
          split <;> simp
        rw [hsplit, card_union_of_disjoint hdis, ← ih hj'.le, ← hbj]
        exact sum_range_succ _ _
    rw [this k.val k.isLt.le]
    refine congrArg card (Finset.ext fun c => ?_)
    rw [mem_inter, mem_Iio, mem_filter, Fin.lt_def]
  have htotal : ∀ T, p T n = T.card := by
    intro T
    have : p T n = ∑ k : Fin n, if k ∈ T then 1 else 0 := by
      simp only [hpdef]
      rw [← Fin.sum_univ_eq_sum_range (b T)]
      exact sum_congr rfl fun k _ => by simp [hbdef]
    rw [this]
    simp
  have hmem : ∀ T (k : Fin n), (if k ∈ T then 1 / (1 + ((T ∩ Iio k).card : ℝ)) else 0)
      = (b T k.val : ℝ) / (1 + p T k.val) := by
    intro T k
    rw [hcount]
    have : b T k.val = if k ∈ T then 1 else 0 := by simp [hbdef]
    rw [this]
    split <;> simp
  -- the two families of constraints
  have hlate : ∀ k : Fin n, (1 : ℝ) ≤ ∑ T, (x T : ℝ) * ((b T k.val : ℝ) / (1 + p T k.val)) := by
    intro k
    have h' : (1 : ℝ) ≤ ((score x (pre id k) k : ℚ) : ℝ) := by exact_mod_cast h1 k
    rw [hsc, hpre] at h'
    simpa only [hmem] using h'
  have havg : ∀ k : Fin n, 0 ≤ ∑ T, (x T : ℝ) *
      (((n : ℝ) - k.val) * ((b T k.val : ℝ) / (1 + p T k.val))
        - ((p T n : ℝ) - p T k.val) / (1 + p T k.val)) := by
    intro k
    have hle : ∀ c ∈ Ici k, ((score x (Iio k) c : ℚ) : ℝ) ≤ ((score x (Iio k) k : ℚ) : ℝ) := by
      intro c hc
      have := hrun.2 k c (by rw [hpre, mem_Iio, not_lt]; exact mem_Ici.1 hc)
      rw [hpre] at this
      exact_mod_cast this
    have hs := sum_le_sum hle
    rw [sum_const, Fin.card_Ici, nsmul_eq_mul, Nat.cast_sub k.isLt.le] at hs
    have hl : ∑ c ∈ Ici k, ((score x (Iio k) c : ℚ) : ℝ)
        = ∑ T, (x T : ℝ) * (((p T n : ℝ) - p T k.val) / (1 + p T k.val)) := by
      simp only [hsc]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [← mul_sum, sum_ite_mem, sum_const, nsmul_eq_mul, hcount]
      have hc : (Ici k ∩ T).card + p T k.val = p T n := by
        rw [htotal, ← hcount, ← card_union_of_disjoint]
        · congr 1
          ext c
          simp only [mem_union, mem_inter, mem_Ici, mem_Iio]
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            rcases le_or_gt k c with h' | h'
            · exact Or.inl ⟨h', h⟩
            · exact Or.inr ⟨h, h'⟩
        · rw [disjoint_left]
          intro c hc hc'
          exact not_lt.2 (mem_Ici.1 (mem_inter.1 hc).1) (mem_Iio.1 (mem_inter.1 hc').2)
      have hc' : ((Ici k ∩ T).card : ℝ) = (p T n : ℝ) - p T k.val := by
        rw [← hc]; push_cast; ring
      rw [hc']
      ring
    rw [hl, hsc] at hs
    simp only [hmem] at hs
    rw [mul_sum] at hs
    have : ∑ T, (x T : ℝ) * (((n : ℝ) - k.val) * ((b T k.val : ℝ) / (1 + p T k.val))
          - ((p T n : ℝ) - p T k.val) / (1 + p T k.val))
        = (∑ T, ((n : ℝ) - k.val) * ((x T : ℝ) * ((b T k.val : ℝ) / (1 + p T k.val))))
          - ∑ T, (x T : ℝ) * (((p T n : ℝ) - p T k.val) / (1 + p T k.val)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by ring
    rw [this]
    linarith
  -- weigh the constraints with the certificate
  have hlow : ((n - h : ℕ) : ℝ) * ((h : ℝ) / n) ≤ ∑ T, (x T : ℝ) *
      ((∑ k ∈ range h, (((k : ℝ) + 1) / (n * (n - k))) *
          ((n - k) * ((b T k : ℝ) / (1 + p T k)) - ((p T n : ℝ) - p T k) / (1 + p T k)))
        + ∑ k ∈ Ico h n, ((h : ℝ) / n) * ((b T k : ℝ) / (1 + p T k))) := by
    simp only [mul_add, mul_sum, sum_add_distrib]
    rw [sum_comm, sum_comm (s := univ) (t := Ico h n)]
    have hA : 0 ≤ ∑ k ∈ range h, ∑ T, (x T : ℝ) * ((((k : ℝ) + 1) / (n * (n - k))) *
          ((n - k) * ((b T k : ℝ) / (1 + p T k)) - ((p T n : ℝ) - p T k) / (1 + p T k))) := by
      refine sum_nonneg fun k hk => ?_
      rw [mem_range] at hk
      have hkn : k < n := by omega
      have hk' : (k : ℝ) < n := by exact_mod_cast hkn
      have hz : (0 : ℝ) ≤ ((k : ℝ) + 1) / (n * (n - k)) :=
        div_nonneg (by positivity) (mul_nonneg hn0.le (by linarith))
      have := mul_nonneg hz (havg ⟨k, hkn⟩)
      rw [mul_sum] at this
      exact le_trans this (le_of_eq (sum_congr rfl fun T _ => by ring))
    have hB : ((n - h : ℕ) : ℝ) * ((h : ℝ) / n)
        ≤ ∑ k ∈ Ico h n, ∑ T, (x T : ℝ) * (((h : ℝ) / n) * ((b T k : ℝ) / (1 + p T k))) := by
      rw [← Nat.card_Ico, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun k hk => ?_
      rw [mem_Ico] at hk
      have := mul_le_mul_of_nonneg_left (hlate ⟨k, hk.2⟩)
        (show (0 : ℝ) ≤ (h : ℝ) / n by positivity)
      rw [mul_one, mul_sum] at this
      exact le_trans this (le_of_eq (sum_congr rfl fun T _ => by ring))
    linarith
  have hup : ∑ T, (x T : ℝ) *
      ((∑ k ∈ range h, (((k : ℝ) + 1) / (n * (n - k))) *
          ((n - k) * ((b T k : ℝ) / (1 + p T k)) - ((p T n : ℝ) - p T k) / (1 + p T k)))
        + ∑ k ∈ Ico h n, ((h : ℝ) / n) * ((b T k : ℝ) / (1 + p T k)))
      ≤ (∑ T, (x T : ℝ)) * (Real.log (n.choose h) / n) := by
    rw [sum_mul]
    refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (hxr T)
    refine ballot_le n hn (b T) (p T) (fun k => ?_) (by simp [hpdef])
      (fun k => by simp only [hpdef, sum_range_succ])
    simp only [hbdef]
    split
    · split <;> omega
    · omega
  have hC : (1 : ℝ) < n.choose h := by
    have : 1 < n.choose h := by
      have h1 : h < n := by omega
      have h2 := Nat.choose_pos h1.le
      have h3 : n.choose h ≠ 1 := fun hc => by
        rcases Nat.choose_eq_one_iff.1 hc with h4 | h4 <;> omega
      omega
    exact_mod_cast this
  have hL : 0 < Real.log (n.choose h) := Real.log_pos hC
  have hCle : Real.log (n.choose h) ≤ (2 * h : ℕ) * Real.log 2 := by
    have : n.choose h ≤ 2 ^ (2 * h) := by
      rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
      · have : j = h := by omega
        subst this
        rw [← hj]
        exact Nat.choose_le_two_pow n _
      · have : j = h := by omega
        subst this
        rw [hj, pow_mul]
        exact Nat.choose_middle_le_pow _
    have h' : (n.choose h : ℝ) ≤ 2 ^ (2 * h) := by exact_mod_cast this
    have := Real.log_le_log (by linarith) h'
    rwa [Real.log_pow] at this
  have h2 : (n : ℝ) ≤ 2 * ((n - h : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * (n - h))
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have key := le_trans hlow hup
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hn0] at key
  rw [div_le_iff₀ (by positivity)]
  set X := ∑ T, (x T : ℝ) with hX
  have hX0 : 0 ≤ X := sum_nonneg fun T _ => hxr T
  have h3 : (n : ℝ) * h ≤ 2 * (X * Real.log (n.choose h)) := by
    have := mul_le_mul_of_nonneg_right h2 hh0
    nlinarith
  have h4 : X * Real.log (n.choose h) ≤ X * ((2 * h : ℕ) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hCle hX0
  push_cast at h4
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  refine le_of_mul_le_mul_right ?_ hhpos
  nlinarith

/-- `α_n ≥ n / (4 log 2)`. -/
theorem alpha_ge (n : ℕ) : (n : ℝ) / (4 * Real.log 2) ≤ alpha n :=
  le_csInf ⟨_, alphaSet_singletons n⟩ fun _ ht => le_of_mem ht

/-! ### Skowron's definitions (Sections 2.1, 2.2 and 4.2) -/

section Election

variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

/-- PAV score of the committee `W`: voter `i` gives `1 + 1/2 + … + 1/|W ∩ A(i)|`. -/
def pavScore (A : N → Finset M) (W : Finset M) : ℚ :=
  ∑ i, ∑ j ∈ range (W ∩ A i).card, 1 / ((j : ℚ) + 1)

/-- `L` lists a winning committee of Seq-PAV in the order of addition: each step adds a
candidate that increases the PAV score most (any tie-breaking). -/
def SeqPAVRun {k : ℕ} (A : N → Finset M) (L : Fin k → M) : Prop :=
  Function.Injective L ∧ ∀ t : Fin k, ∀ c ∉ pre L t,
    pavScore A (insert c (pre L t)) ≤ pavScore A (insert (L t) (pre L t))

/-- Increase of the PAV score when `c` is added to `W`. -/
def gain (A : N → Finset M) (W : Finset M) (c : M) : ℚ :=
  ∑ i, if c ∈ A i then 1 / (((W ∩ A i).card : ℚ) + 1) else 0

lemma pavScore_insert (A : N → Finset M) {W : Finset M} {c : M} (hc : c ∉ W) :
    pavScore A (insert c W) = pavScore A W + gain A W c := by
  unfold pavScore gain
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : c ∈ A i
  · rw [insert_inter_of_mem h, card_insert_of_notMem (fun h' => hc (mem_inter.1 h').1),
      sum_range_succ, if_pos h]
  · rw [insert_inter_of_notMem h, if_neg h, add_zero]

lemma gain_anti (A : N → Finset M) {W W' : Finset M} (h : W ⊆ W') (c : M) :
    gain A W' c ≤ gain A W c := by
  refine sum_le_sum fun i _ => ?_
  split
  · have : (((W ∩ A i).card : ℚ) + 1) ≤ ((W' ∩ A i).card : ℚ) + 1 := by
      exact_mod_cast Nat.add_le_add_right
        (card_le_card (inter_subset_inter_right h)) 1
    exact one_div_le_one_div_of_le (by positivity) this
  · exact le_rfl

/-- `Δ(A,k,W)` for the run `L` of length `k+1` (p. 14). -/
def deltaRun {k : ℕ} (A : N → Finset M) (L : Fin (k + 1) → M) : ℚ :=
  (pavScore A (univ.image L) - pavScore A ((univ.image L).erase (L (Fin.last k))))
    / Fintype.card N

lemma erase_last {k : ℕ} {L : Fin (k + 1) → M} (hL : Function.Injective L) :
    (univ.image L).erase (L (Fin.last k)) = pre L (Fin.last k) := by
  unfold pre
  rw [← image_erase hL]
  refine congrArg (image L) (Finset.ext fun a => ?_)
  rw [mem_erase, mem_Iio, Fin.lt_last_iff_ne_last]
  simp

lemma insert_last {k : ℕ} {L : Fin (k + 1) → M} (hL : Function.Injective L) :
    insert (L (Fin.last k)) (pre L (Fin.last k)) = univ.image L := by
  rw [← erase_last hL, insert_erase (mem_image_of_mem _ (mem_univ _))]

lemma last_notMem {k : ℕ} {L : Fin k → M} (hL : Function.Injective L) (t : Fin k) :
    L t ∉ pre L t := by
  intro h
  obtain ⟨a, ha, hat⟩ := mem_image.1 h
  rw [hL hat] at ha
  exact lt_irrefl t (mem_Iio.1 ha)

/-- The last marginal gain is at most `n / α_k`. -/
lemma last_gain {k : ℕ} (A : N → Finset M) (L : Fin (k + 1) → M) (hL : SeqPAVRun A L) :
    (gain A (pre L (Fin.last k)) (L (Fin.last k)) : ℝ)
      ≤ (Fintype.card N : ℝ) * (4 * Real.log 2) / (k + 1 : ℕ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set δ := gain A (pre L (Fin.last k)) (L (Fin.last k)) with hδ
  have hδ0 : 0 ≤ δ := sum_nonneg fun i _ => by split <;> positivity
  rcases hδ0.eq_or_lt with h0 | hpos
  · rw [← h0, Rat.cast_zero]
    positivity
  -- the profile restricted to the committee, scaled by 1/δ
  set ball : N → Finset (Fin (k + 1)) := fun i => univ.filter fun j => L j ∈ A i with hball
  set x : Finset (Fin (k + 1)) → ℚ := fun T => (∑ i, if ball i = T then 1 else 0) / δ with hx
  have hsc : ∀ (t c : Fin (k + 1)), score x (Iio t) c = gain A (pre L t) (L c) / δ := by
    intro t c
    have h1 : ∀ T : Finset (Fin (k + 1)),
        (if c ∈ T then x T / (1 + ((T ∩ Iio t).card : ℚ)) else 0)
        = (∑ i, if ball i = T then
            (if c ∈ T then 1 / (1 + ((T ∩ Iio t).card : ℚ)) else 0) else 0) / δ := by
      intro T
      split
      · simp only [hx]
        rw [div_right_comm, sum_div]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        split <;> simp
      · simp
    unfold score
    rw [sum_congr rfl fun T _ => h1 T, ← sum_div, sum_comm]
    congr 1
    unfold gain
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq univ (ball i), if_pos (mem_univ _)]
    have h2 : c ∈ ball i ↔ L c ∈ A i := by simp [hball]
    have h3 : (ball i ∩ Iio t).card = (pre L t ∩ A i).card := by
      rw [← card_image_of_injective _ hL.1]
      congr 1
      ext b
      simp only [mem_image, mem_inter, hball, mem_filter, mem_univ, true_and, pre, mem_Iio]
      constructor
      · rintro ⟨j, ⟨hj, hjt⟩, rfl⟩
        exact ⟨⟨j, hjt, rfl⟩, hj⟩
      · rintro ⟨⟨j, hjt, rfl⟩, hj⟩
        exact ⟨j, ⟨hj, hjt⟩, rfl⟩
    simp only [h2, h3]
    split
    · rw [add_comm]
    · rfl
  have hgreedy : ∀ (t : Fin (k + 1)), ∀ c ∉ pre L t,
      gain A (pre L t) c ≤ gain A (pre L t) (L t) := by
    intro t c hc
    have := hL.2 t c hc
    rw [pavScore_insert A hc, pavScore_insert A (last_notMem hL.1 t)] at this
    linarith
  have hpre : ∀ t : Fin (k + 1), pre id t = Iio t := fun t => image_id
  have hfeas : (((Fintype.card N : ℚ) / δ : ℚ) : ℝ) ∈ alphaSet (k + 1) := by
    refine ⟨x, fun T => div_nonneg (sum_nonneg fun i _ => by split <;> norm_num) hpos.le,
      ⟨Function.injective_id, fun t c hc => ?_⟩, fun t => ?_, ?_⟩
    · rw [hpre] at hc ⊢
      rw [hsc, id, hsc]
      refine div_le_div_of_nonneg_right (hgreedy t (L c) fun h => hc ?_) hpos.le
      obtain ⟨a, ha, hac⟩ := mem_image.1 h
      rwa [hL.1 hac] at ha
    · rw [hpre, hsc, le_div_iff₀ hpos, one_mul]
      have ht : t ≤ Fin.last k := Fin.le_last t
      have hsub : pre L t ⊆ pre L (Fin.last k) := image_subset_image (Iio_subset_Iio ht)
      have hfree : L (Fin.last k) ∉ pre L t := fun h => last_notMem hL.1 _ (hsub h)
      exact le_trans (gain_anti A hsub _) (hgreedy t _ hfree)
    · have : ∑ T, x T = (Fintype.card N : ℚ) / δ := by
        simp only [hx, ← sum_div]
        rw [sum_comm]
        simp
      rw [this]
  have h := le_of_mem hfeas
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hpos
  rw [Rat.cast_div, Rat.cast_natCast, le_div_iff₀ hδr, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **`Δ(A,k,W) ≤ 4 log 2 / k` for every profile and every winning committee.** -/
theorem delta_le {k : ℕ} [Nonempty N] (A : N → Finset M) (L : Fin (k + 1) → M)
    (hL : SeqPAVRun A L) : (deltaRun A L : ℝ) ≤ 4 * Real.log 2 / (k + 1 : ℕ) := by
  have hn : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  have h1 : deltaRun A L
      = gain A (pre L (Fin.last k)) (L (Fin.last k)) / Fintype.card N := by
    unfold deltaRun
    rw [erase_last hL.1, ← insert_last hL.1,
      pavScore_insert A (last_notMem hL.1 _), add_sub_cancel_left]
  rw [h1, Rat.cast_div, Rat.cast_natCast, div_le_iff₀ hn]
  refine le_trans (last_gain A L hL) (le_of_eq ?_)
  ring

end Election

/-- Definition 1: `g` is a `k`-proportionality guarantee of Seq-PAV for `ℓ`-large groups. -/
def IsGuarantee (ℓ k : ℕ) (g : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → k ≤ m → ∀ (A : Fin n → Finset (Fin m)) (V : Finset (Fin n))
    (L : Fin k → Fin m), (ℓ : ℝ) * n / k ≤ V.card → SeqPAVRun A L →
    g ≤ ((univ.filter fun c => ∀ i ∈ V, c ∈ A i).card : ℝ) →
    g ≤ (∑ i ∈ V, ((univ.image L ∩ A i).card : ℝ)) / V.card

/-- Definition 2: the `k`-proportionality degree of Seq-PAV. -/
noncomputable def degree (ℓ k : ℕ) : ℝ := sSup {g | IsGuarantee ℓ k g}

/-- **Main theorem.** -/
theorem guarantee (ℓ k : ℕ) (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    IsGuarantee ℓ k (ℓ / (4 * Real.log 2) - 1) := by
  intro n m hn _ A V L hV hL hcoh
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set g : ℝ := ℓ / (4 * Real.log 2) - 1 with hg
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hVpos : (0 : ℝ) < V.card := lt_of_lt_of_le (by positivity) hV
  by_contra hcon
  rw [not_le, div_lt_iff₀ hVpos] at hcon
  -- a commonly approved candidate outside the committee
  obtain ⟨c, hcV, hcW⟩ : ∃ c, (∀ i ∈ V, c ∈ A i) ∧ c ∉ univ.image L := by
    by_contra h
    push Not at h
    have hsub : (univ.filter fun c => ∀ i ∈ V, c ∈ A i) ⊆ univ.image L :=
      fun c hc => h c (mem_filter.1 hc).2
    have : ∑ i ∈ V, g ≤ ∑ i ∈ V, ((univ.image L ∩ A i).card : ℝ) := by
      refine sum_le_sum fun i hi => le_trans hcoh ?_
      exact_mod_cast card_le_card fun c hc =>
        mem_inter.2 ⟨hsub hc, (mem_filter.1 hc).2 i hi⟩
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have hcW' : c ∉ pre L (Fin.last j) := fun h => by
    obtain ⟨a, -, ha⟩ := mem_image.1 h
    exact hcW (mem_image.2 ⟨a, mem_univ _, ha⟩)
  have h1 : (gain A (pre L (Fin.last j)) c : ℝ)
      ≤ gain A (pre L (Fin.last j)) (L (Fin.last j)) := by
    have := hL.2 (Fin.last j) c hcW'
    rw [pavScore_insert A hcW', pavScore_insert A (last_notMem hL.1 _)] at this
    exact_mod_cast le_of_add_le_add_left this
  have h2 : ∑ i ∈ V, 1 / (((univ.image L ∩ A i).card : ℝ) + 1)
      ≤ (gain A (pre L (Fin.last j)) c : ℝ) := by
    unfold gain
    rw [Rat.cast_sum]
    refine le_trans (sum_le_sum fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ V) fun i _ _ => ?_)
    · rw [if_pos (hcV i hi)]
      push_cast
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (pre L (Fin.last j) ∩ A i).card ≤ (univ.image L ∩ A i).card :=
        card_le_card (inter_subset_inter_right (image_subset_image (subset_univ _)))
      exact_mod_cast Nat.add_le_add_right this 1
    · split
      · push_cast; positivity
      · simp
  have h3 := sq_sum_div_le_sum_sq_div V (fun _ => (1 : ℝ))
    (g := fun i => ((univ.image L ∩ A i).card : ℝ) + 1) (fun i _ => by positivity)
  simp only [sum_const, nsmul_eq_mul, mul_one, one_pow, sum_add_distrib] at h3
  have h4 := last_gain A L hL
  rw [Fintype.card_fin] at h4
  have h5 := le_trans h3 (le_trans h2 (le_trans h1 h4))
  have hsum0 : 0 ≤ ∑ i ∈ V, ((univ.image L ∩ A i).card : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hg1 : g + 1 = ℓ / (4 * Real.log 2) := by rw [hg]; ring
  have h6 : (V.card : ℝ) ^ 2 / ((∑ i ∈ V, ((univ.image L ∩ A i).card : ℝ)) + V.card)
      > (V.card : ℝ) / (g + 1) := by
    rw [gt_iff_lt, div_lt_div_iff₀ (by rw [hg1]; positivity) (by linarith), sq,
      mul_assoc]
    exact mul_lt_mul_of_pos_left (by linarith) hVpos
  have h7 : (n : ℝ) * (4 * Real.log 2) / (j + 1 : ℕ) ≤ (V.card : ℝ) / (g + 1) := by
    rw [hg1, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hℓ0]
    rw [div_le_iff₀ (by positivity)] at hV
    have := mul_le_mul_of_nonneg_right hV (show (0 : ℝ) ≤ 4 * Real.log 2 by positivity)
    nlinarith
  linarith

/-- Guarantees never exceed `k`, so the supremum in Definition 2 is a real supremum. -/
lemma guarantee_le (ℓ k : ℕ) (hℓk : ℓ ≤ k) (hk : 1 ≤ k) {g : ℝ} (h : IsGuarantee ℓ k g) :
    g ≤ k := by
  by_contra hcon
  rw [not_le] at hcon
  set m := ⌈g⌉₊ + k with hm
  have hkm : k ≤ m := by omega
  -- one voter who approves everything
  set L : Fin k → Fin m := Fin.castLE hkm with hL
  have hrun : SeqPAVRun (fun _ : Fin 1 => (univ : Finset (Fin m))) L := by
    refine ⟨Fin.castLE_injective _, fun t c hc => ?_⟩
    have h1 : L t ∉ pre L t := last_notMem (Fin.castLE_injective _) t
    rw [pavScore_insert _ hc, pavScore_insert _ h1]
    simp [gain]
  have hgm : g ≤ (m : ℝ) := le_trans (Nat.le_ceil g) (by exact_mod_cast (by omega : ⌈g⌉₊ ≤ m))
  have := h 1 m one_pos hkm (fun _ => univ) univ L (by
    rw [card_univ, Fintype.card_fin, Nat.cast_one, mul_one, div_le_one (by exact_mod_cast hk)]
    exact_mod_cast hℓk) hrun (by simpa using hgm)
  simp only [univ_unique, Fin.default_eq_zero, inter_univ, sum_singleton, card_singleton,
    Nat.cast_one, div_one] at this
  rw [card_image_of_injective _ (Fin.castLE_injective _), card_univ, Fintype.card_fin] at this
  linarith

/-- **`d_seqPAV(ℓ,k) ≥ ℓ/(4 log 2) − 1`.** -/
theorem degree_ge (ℓ k : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    (ℓ : ℝ) / (4 * Real.log 2) - 1 ≤ degree ℓ k :=
  le_csSup ⟨k, fun _ h => guarantee_le ℓ k hℓk (le_trans hℓ hℓk) h⟩
    (guarantee ℓ k hℓ (le_trans hℓ hℓk))

/-- The constant is at least `0.36`. -/
theorem degree_ge_num (ℓ k : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    0.36 * (ℓ : ℝ) - 1 ≤ degree ℓ k := by
  refine le_trans ?_ (degree_ge ℓ k hℓ hℓk)
  have h1 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h2 : 0.36 * (ℓ : ℝ) ≤ ℓ / (4 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 := Real.log_two_lt_d9
    have h4 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    nlinarith
  linarith

/-- Non-vacuity: a profile, an `ℓ`-large cohesive group and a winning committee exist, the
premise of Definition 1 holds with a positive bound, and the theorem applies. -/
example : ∃ (A : Fin 1 → Finset (Fin 3)) (V : Finset (Fin 1)) (L : Fin 3 → Fin 3),
    SeqPAVRun A L ∧ ((3 : ℕ) : ℝ) * (1 : ℕ) / (3 : ℕ) ≤ V.card ∧
    (0 : ℝ) < (3 : ℕ) / (4 * Real.log 2) - 1 ∧
    ((3 : ℕ) : ℝ) / (4 * Real.log 2) - 1
      ≤ ((univ.filter fun c => ∀ i ∈ V, c ∈ A i).card : ℝ) := by
  have h1 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_two_gt_d9
  refine ⟨fun _ => univ, univ, id, ⟨Function.injective_id, fun t c hc => ?_⟩, by norm_num,
    ?_, ?_⟩
  · have h4 : id t ∉ pre id t := last_notMem Function.injective_id t
    rw [pavScore_insert _ hc, pavScore_insert _ h4]
    simp [gain]
  · rw [sub_pos, one_lt_div (by positivity)]
    push_cast
    linarith
  · have h5 : ((3 : ℕ) : ℝ) / (4 * Real.log 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith
    have h6 : (univ.filter fun c : Fin 3 => ∀ i ∈ (univ : Finset (Fin 1)), c ∈ (univ : Finset (Fin 3)))
        = univ := filter_true_of_mem fun _ _ _ _ => mem_univ _
    rw [h6, card_univ, Fintype.card_fin]
    linarith

end SkowronSeqPAV

#print axioms SkowronSeqPAV.guarantee
#print axioms SkowronSeqPAV.degree_ge_num
#print axioms SkowronSeqPAV.delta_le
