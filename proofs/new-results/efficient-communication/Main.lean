import Mathlib

/-! Efficient Communication Conjecture (Mao, Paes Leme, Wang, arXiv 2106.02150, Sec. 3.4).
A special case, not the conjecture: two rounds suffice for two seller costs `l < h` and any number of
buyer values when exactly two buyer values exceed `h` and all others are at most `h`.
Buyer values are `v 0 < v 1 < ... < v (K+1)`; `v K` and `v (K+1)` are the two values above `h`.
A market is a nonnegative mass vector on the values. -/

open Finset

namespace ECC

variable (v : ℕ → ℝ) (K : ℕ)

/-- A market: nonnegative masses on the indices `0, ..., K+1`. -/
def Mkt (x : ℕ → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∀ i, K + 2 ≤ i → x i = 0

/-- Mass of buyers with index at least `i`. -/
def tail (x : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Ico i (K + 2), x j

/-- Seller profit at cost `c` from posting the price `v i`. -/
def rev (c : ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ := (v i - c) * tail K x i

/-- Optimal seller profit. -/
noncomputable def Rv (c : ℝ) (x : ℕ → ℝ) : ℝ :=
  (range (K + 2)).sup' (nonempty_range_iff.2 (by omega)) (rev v K c x)

/-- Buyer surplus at price `v i`. -/
def surplus (x : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Ico i (K + 2), x j * (v j - v i)

lemma exists_opt (c : ℝ) (x : ℕ → ℝ) :
    ((range (K + 2)).filter (fun i => rev v K c x i = Rv v K c x)).Nonempty := by
  obtain ⟨i, hi, e⟩ := exists_mem_eq_sup' (s := range (K + 2))
    (nonempty_range_iff.2 (by omega)) (rev v K c x)
  exact ⟨i, mem_filter.2 ⟨hi, e.symm⟩⟩

/-- Buyer surplus: the seller breaks ties in the buyer's favour. -/
noncomputable def Bv (c : ℝ) (x : ℕ → ℝ) : ℝ :=
  ((range (K + 2)).filter (fun i => rev v K c x i = Rv v K c x)).sup'
    (exists_opt v K c x) (surplus v K x)

/-- Efficient total surplus. -/
def Wv (c : ℝ) (x : ℕ → ℝ) : ℝ := ∑ j ∈ range (K + 2), x j * max (v j - c) 0

/-- Trade at cost `c` in market `x` is efficient. -/
def Eff (c : ℝ) (x : ℕ → ℝ) : Prop := Bv v K c x + Rv v K c x = Wv v K c x

variable {v K}

lemma rev_le_Rv (c : ℝ) (x : ℕ → ℝ) {i : ℕ} (hi : i < K + 2) : rev v K c x i ≤ Rv v K c x :=
  le_sup' (rev v K c x) (mem_range.2 hi)

lemma Rv_le {c : ℝ} {x : ℕ → ℝ} {M : ℝ} (h : ∀ i < K + 2, rev v K c x i ≤ M) :
    Rv v K c x ≤ M :=
  sup'_le _ _ (fun i hi => h i (mem_range.1 hi))

lemma surplus_le_Bv {c : ℝ} {x : ℕ → ℝ} {i : ℕ} (hi : i < K + 2)
    (h : rev v K c x i = Rv v K c x) : surplus v K x i ≤ Bv v K c x :=
  le_sup' (surplus v K x) (mem_filter.2 ⟨mem_range.2 hi, h⟩)

lemma tail_nonneg {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ℕ) : 0 ≤ tail K x i :=
  sum_nonneg (fun j _ => hx j)

lemma tail_succ (x : ℕ → ℝ) {i : ℕ} (hi : i < K + 2) : tail K x i = x i + tail K x (i + 1) :=
  sum_eq_sum_Ico_succ_bot hi _

lemma tail_top (x : ℕ → ℝ) : tail K x (K + 1) = x (K + 1) := by
  rw [tail_succ x (by omega)]; simp [tail]

lemma tail_K (x : ℕ → ℝ) : tail K x K = x K + x (K + 1) := by
  rw [tail_succ x (by omega), tail_top]

lemma tail_add (x y : ℕ → ℝ) (i : ℕ) : tail K (x + y) i = tail K x i + tail K y i := by
  simp [tail, sum_add_distrib]

lemma Rv_nonneg {c : ℝ} {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hc : c < v (K + 1)) :
    0 ≤ Rv v K c x := by
  refine le_trans ?_ (rev_le_Rv c x (i := K + 1) (by omega))
  exact mul_nonneg (by linarith) (tail_nonneg hx _)

lemma Rv_add_le (c : ℝ) (x y : ℕ → ℝ) : Rv v K c (x + y) ≤ Rv v K c x + Rv v K c y := by
  refine Rv_le (fun i hi => ?_)
  have : rev v K c (x + y) i = rev v K c x i + rev v K c y i := by
    simp only [rev, tail_add]; ring
  rw [this]; exact add_le_add (rev_le_Rv c x hi) (rev_le_Rv c y hi)

lemma sum_apply_list (i : ℕ) (s : List (ℕ → ℝ)) : s.sum i = (s.map (fun z => z i)).sum := by
  induction s with
  | nil => simp
  | cons a t ih => simp [ih]

lemma Rv_zero (c : ℝ) : Rv v K c 0 = 0 := by
  have : rev v K c 0 = fun _ => 0 := by funext i; simp [rev, tail]
  unfold Rv; rw [this]; exact sup'_const _ _

lemma Rv_sum_le (c : ℝ) (s : List (ℕ → ℝ)) : Rv v K c s.sum ≤ (s.map (Rv v K c)).sum := by
  induction s with
  | nil => simp [Rv_zero]
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    exact le_trans (Rv_add_le c a t.sum) (by linarith)

lemma Wv_sum (c : ℝ) (s : List (ℕ → ℝ)) : Wv v K c s.sum = (s.map (Wv v K c)).sum := by
  induction s with
  | nil => simp [Wv]
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons, ← ih]
    simp [Wv, add_mul, sum_add_distrib]

lemma surplus_add_rev (c : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    surplus v K x i + rev v K c x i = ∑ j ∈ Ico i (K + 2), x j * (v j - c) := by
  simp only [surplus, rev, tail, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by ring)

/-- Buyer and seller surplus never exceed the efficient surplus. -/
lemma Bv_add_Rv_le (c : ℝ) {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Bv v K c x + Rv v K c x ≤ Wv v K c x := by
  have : Bv v K c x ≤ Wv v K c x - Rv v K c x := by
    refine sup'_le _ _ (fun i hi => ?_)
    rw [mem_filter] at hi
    have h1 := surplus_add_rev (v := v) (K := K) c x i
    have h2 : ∑ j ∈ Ico i (K + 2), x j * (v j - c) ≤ Wv v K c x := by
      calc ∑ j ∈ Ico i (K + 2), x j * (v j - c)
          ≤ ∑ j ∈ Ico i (K + 2), x j * max (v j - c) 0 :=
            sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hx j))
        _ ≤ Wv v K c x := by
            refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => ?_)
            · exact mem_range.2 (mem_Ico.1 hj).2
            · exact mul_nonneg (hx j) (le_max_right _ _)
    rw [hi.2] at h1; linarith
  linarith

/-- An optimal price below which no buyer with a value above cost has mass. -/
def Low (v : ℕ → ℝ) (K : ℕ) (c : ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ i < K + 2, rev v K c x i = Rv v K c x ∧ ∀ j < i, c < v j → x j = 0

lemma Eff_of_Low (hv : StrictMono v) {c : ℝ} {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hc : c < v (K + 1)) (h : Low v K c x) : Eff v K c x := by
  obtain ⟨i, hi, hopt, hlow⟩ := h
  refine le_antisymm (Bv_add_Rv_le c hx) ?_
  have h1 := surplus_add_rev (v := v) (K := K) c x i
  have h2 := surplus_le_Bv hi hopt
  have h3 : Wv v K c x = ∑ j ∈ Ico i (K + 2), x j * (v j - c) := by
    have hsplit : Wv v K c x = ∑ j ∈ Ico i (K + 2), x j * max (v j - c) 0 := by
      unfold Wv
      refine (sum_subset (fun j hj => mem_range.2 (mem_Ico.1 hj).2) (fun j hj hnj => ?_)).symm
      have hji : j < i := by
        rw [mem_range] at hj; rw [mem_Ico] at hnj; omega
      rcases lt_or_ge c (v j) with hcv | hcv
      · rw [hlow j hji hcv, zero_mul]
      · rw [max_eq_right (by linarith), mul_zero]
    rw [hsplit]
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_Ico] at hj
    rcases le_or_gt c (v i) with hci | hci
    · have : v i ≤ v j := hv.monotone hj.1
      rw [max_eq_left (by linarith)]
    · have hR := Rv_nonneg (K := K) (v := v) hx hc
      have ht : tail K x i = 0 := by
        refine le_antisymm ?_ (tail_nonneg hx i)
        by_contra hpos
        have : rev v K c x i < 0 := mul_neg_of_neg_of_pos (by linarith) (not_le.1 hpos)
        linarith
      have : x j = 0 := (sum_eq_zero_iff_of_nonneg (fun k _ => hx k)).1 ht j (mem_Ico.2 hj)
      simp [this]
  rw [h3, ← h1, hopt]; linarith

/-- A segmentation of `p`. -/
def Seg (K : ℕ) (p : ℕ → ℝ) (s : List (ℕ → ℝ)) : Prop := (∀ x ∈ s, Mkt K x) ∧ s.sum = p

/-- Segmentation into markets with efficient trade at cost `c` that does not raise profit
(Bergemann, Brooks, Morris). -/
lemma bbm (hv : StrictMono v) {c : ℝ} (hc : c < v (K + 1)) :
    ∀ (n : ℕ) (x : ℕ → ℝ), Mkt K x →
      ((range (K + 2)).filter (fun j => 0 < x j ∧ c < v j)).card = n →
      ∃ s, Seg K x s ∧ (s.map (Rv v K c)).sum = Rv v K c x ∧
        ∀ z ∈ s, Low v K c z ∧ ∀ i, z i ≤ x i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  set S := (range (K + 2)).filter (fun j => 0 < x j ∧ c < v j) with hS
  have memS : ∀ j, j ∈ S ↔ j < K + 2 ∧ 0 < x j ∧ c < v j := by
    intro j; rw [hS, mem_filter, mem_range]
  have zero_of : ∀ j, j < K + 2 → j ∉ S → c < v j → x j = 0 := by
    intro j hj hjS hcv
    refine le_antisymm (not_lt.1 (fun hpos => hjS ((memS j).2 ⟨hj, hpos, hcv⟩))) (hx.1 j)
  rcases S.eq_empty_or_nonempty with hE | hne
  · have htop : x (K + 1) = 0 := zero_of _ (by omega) (by simp [hE]) hc
    have hrtop : rev v K c x (K + 1) = 0 := by rw [rev, tail_top, htop, mul_zero]
    have hR : Rv v K c x = 0 := by
      refine le_antisymm (Rv_le (fun i hi => ?_)) (Rv_nonneg hx.1 hc)
      rcases le_or_gt (v i) c with h1 | h1
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (tail_nonneg hx.1 _)
      · have : tail K x i = 0 := by
          refine sum_eq_zero (fun j hj => ?_)
          rw [mem_Ico] at hj
          exact zero_of j hj.2 (by simp [hE]) (lt_of_lt_of_le h1 (hv.monotone hj.1))
        rw [rev, this, mul_zero]
    refine ⟨[x], ⟨by simpa using hx, by simp⟩, by simp, ?_⟩
    intro z hz
    rw [List.mem_singleton] at hz; subst hz
    exact ⟨⟨K + 1, by omega, by rw [hrtop, hR],
      fun j hj hcv => zero_of j (by omega) (by simp [hE]) hcv⟩, fun i => le_rfl⟩
  -- extract an equal-revenue market on the support `S`
  let g : ℕ → ℝ := fun j => 1 / (v j - c)
  have gpos : ∀ j ∈ S, 0 < g j := fun j hj =>
    one_div_pos.2 (by have := ((memS j).1 hj).2.2; linarith)
  let τ : ℕ → ℝ := fun i => (S.filter (fun j => i ≤ j)).fold max 0 g
  have τnonneg : ∀ i, 0 ≤ τ i := fun i => (le_fold_max _).2 (Or.inl le_rfl)
  have τ_of : ∀ i, ∀ k ∈ S, i ≤ k → (∀ j ∈ S, i ≤ j → k ≤ j) → τ i = g k := by
    intro i k hk hik hmin
    refine le_antisymm ?_ ?_
    · refine (fold_max_le _).2 ⟨(gpos k hk).le, fun j hj => ?_⟩
      rw [mem_filter] at hj
      have hkj := hv.monotone (hmin j hj.1 hj.2)
      have := ((memS k).1 hk).2.2
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · exact (le_fold_max _).2 (Or.inr ⟨k, mem_filter.2 ⟨hk, hik⟩, le_rfl⟩)
  have first : ∀ i, (∃ j ∈ S, i ≤ j) →
      ∃ k ∈ S, i ≤ k ∧ (∀ j ∈ S, i ≤ j → k ≤ j) := by
    intro i ⟨j, hj, hij⟩
    have hne' : (S.filter (fun j => i ≤ j)).Nonempty := ⟨j, mem_filter.2 ⟨hj, hij⟩⟩
    have hm := min'_mem _ hne'
    rw [mem_filter] at hm
    exact ⟨_, hm.1, hm.2, fun j hj hij => min'_le _ j (mem_filter.2 ⟨hj, hij⟩)⟩
  have τ_none : ∀ i, (¬ ∃ j ∈ S, i ≤ j) → τ i = 0 := by
    intro i h
    have : S.filter (fun j => i ≤ j) = ∅ :=
      filter_eq_empty_iff.2 (fun j hj hij => h ⟨j, hj, hij⟩)
    simp only [τ, this, fold_empty]
  have τtop : ∀ i, K + 2 ≤ i → τ i = 0 := fun i hi => τ_none i (fun ⟨j, hj, hij⟩ => by
    have := ((memS j).1 hj).1; omega)
  have step_in : ∀ i ∈ S, τ (i + 1) < τ i := by
    intro i hi
    rw [τ_of i i hi le_rfl (fun j _ h => h)]
    by_cases h : ∃ j ∈ S, i + 1 ≤ j
    · obtain ⟨k, hk, hik, hmin⟩ := first _ h
      rw [τ_of _ k hk hik hmin]
      have h1 := hv (show i < k by omega)
      have := ((memS i).1 hi).2.2
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    · rw [τ_none _ h]; exact gpos i hi
  have step_out : ∀ i ∉ S, τ (i + 1) = τ i := by
    intro i hi
    have : S.filter (fun j => i + 1 ≤ j) = S.filter (fun j => i ≤ j) := by
      refine filter_congr (fun j hj => ?_)
      have : j ≠ i := fun h => hi (h ▸ hj)
      omega
    simp only [τ, this]
  let e : ℕ → ℝ := fun i => τ i - τ (i + 1)
  have epos : ∀ i ∈ S, 0 < e i := fun i hi => sub_pos.2 (step_in i hi)
  have ezero : ∀ i ∉ S, e i = 0 := fun i hi => sub_eq_zero.2 (step_out i hi).symm
  obtain ⟨m, hm, hmin⟩ := exists_min_image S (fun j => x j / e j) hne
  set t := x m / e m with ht
  have tpos : 0 < t := div_pos ((memS m).1 hm).2.1 (epos m hm)
  let y : ℕ → ℝ := fun i => t * e i
  have y0 : ∀ i, 0 ≤ y i := by
    intro i
    by_cases hi : i ∈ S
    · exact mul_nonneg tpos.le (epos i hi).le
    · simp [y, ezero i hi]
  have yle : ∀ i, y i ≤ x i := by
    intro i
    by_cases hi : i ∈ S
    · have := hmin i hi
      rw [le_div_iff₀ (epos i hi)] at this
      exact this
    · simp [y, ezero i hi, hx.1 i]
  have yM : Mkt K y := ⟨y0, fun i hi => le_antisymm (hx.2 i hi ▸ yle i) (y0 i)⟩
  let r : ℕ → ℝ := fun i => x i - y i
  have r0 : ∀ i, 0 ≤ r i := fun i => sub_nonneg.2 (yle i)
  have rle : ∀ i, r i ≤ x i := fun i => sub_le_self _ (y0 i)
  have rM : Mkt K r := ⟨r0, fun i hi => le_antisymm (hx.2 i hi ▸ rle i) (r0 i)⟩
  have hxry : x = y + r := by funext i; simp [r]
  have ytail : ∀ i ≤ K + 2, tail K y i = t * τ i := by
    intro i hi
    have key : ∀ d i, i + d = K + 2 → tail K y i = t * τ i := by
      intro d
      induction d with
      | zero =>
        intro i h
        have : i = K + 2 := by omega
        subst this
        simp [tail, τtop (K + 2) le_rfl]
      | succ d ihd =>
        intro i h
        rw [tail_succ y (by omega), ihd (i + 1) (by omega)]
        simp only [y, e]; ring
    exact key (K + 2 - i) i (by omega)
  have yrev_le : ∀ i < K + 2, rev v K c y i ≤ t := by
    intro i hi
    rw [rev, ytail i (by omega)]
    by_cases h : ∃ j ∈ S, i ≤ j
    · obtain ⟨k, hk, hik, hkmin⟩ := first _ h
      rw [τ_of _ k hk hik hkmin]
      have hck := ((memS k).1 hk).2.2
      have h1 := hv.monotone hik
      have : (v i - c) * g k ≤ 1 := by
        simp only [g, mul_one_div]
        rw [div_le_one (by linarith)]; linarith
      calc (v i - c) * (t * g k) = t * ((v i - c) * g k) := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left this tpos.le
        _ = t := mul_one t
    · rw [τ_none _ h]; simpa using tpos.le
  have yrev_eq : ∀ i ∈ S, rev v K c y i = t := by
    intro i hi
    have hiN := ((memS i).1 hi).1
    have hci := ((memS i).1 hi).2.2
    rw [rev, ytail i (by omega), τ_of i i hi le_rfl (fun j _ h => h)]
    have : v i - c ≠ 0 := by intro h; linarith
    simp only [g]; field_simp
  have Ry : Rv v K c y = t := by
    obtain ⟨j, hj⟩ := hne
    refine le_antisymm (Rv_le yrev_le) ?_
    rw [← yrev_eq j hj]; exact rev_le_Rv c y ((memS j).1 hj).1
  have ylow : Low v K c y := by
    have hm' := min'_mem S hne
    refine ⟨S.min' hne, ((memS _).1 hm').1, by rw [yrev_eq _ hm', Ry], fun j hj _ => ?_⟩
    have : j ∉ S := fun h => absurd (min'_le S j h) (not_le.2 hj)
    simp [y, ezero j this]
  have tx : ∀ k ∈ S, t ≤ rev v K c x k := by
    intro k hk
    have hck := ((memS k).1 hk).2.2
    rw [← yrev_eq k hk]
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => yle j)) (by linarith)
  have tR : t ≤ Rv v K c x := by
    obtain ⟨j, hj⟩ := hne
    exact (tx j hj).trans (rev_le_Rv c x ((memS j).1 hj).1)
  have Rr : Rv v K c r = Rv v K c x - t := by
    refine le_antisymm (Rv_le (fun i hi => ?_)) ?_
    · have hsplit : rev v K c r i = rev v K c x i - t * ((v i - c) * τ i) := by
        have : tail K r i = tail K x i - tail K y i := by simp [tail, r, sum_sub_distrib]
        rw [rev, rev, this, ytail i (by omega)]; ring
      rcases le_or_gt (v i) c with h1 | h1
      · have : rev v K c r i ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (tail_nonneg r0 _)
        linarith
      have tail_eq : ∀ k, i ≤ k → k ≤ K + 2 → (∀ j, i ≤ j → j < k → j ∉ S) →
          tail K x i = tail K x k := by
        intro k hik hk hnot
        have : ∑ j ∈ Ico i k, x j = 0 := sum_eq_zero (fun j hj => by
          rw [mem_Ico] at hj
          exact zero_of j (by omega) (hnot j hj.1 hj.2)
            (lt_of_lt_of_le h1 (hv.monotone hj.1)))
        rw [tail, ← sum_Ico_consecutive x hik hk, this, zero_add]; rfl
      by_cases h : ∃ j ∈ S, i ≤ j
      · obtain ⟨k, hk, hik, hkmin⟩ := first _ h
        have hkN := ((memS k).1 hk).1
        have hck := ((memS k).1 hk).2.2
        have hvik := hv.monotone hik
        have htl : tail K x i = tail K x k := tail_eq k hik (by omega)
          (fun j h1 h2 hj => absurd (hkmin j hj h1) (by omega))
        have hkk : rev v K c x k ≤ Rv v K c x := rev_le_Rv c x hkN
        have htk := tx k hk
        set lam := (v i - c) / (v k - c) with hlam
        have lam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
        have lam1 : lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have hne0 : v k - c ≠ 0 := by intro h; linarith
        have e1 : (v i - c) * τ i = lam := by
          rw [τ_of _ k hk hik hkmin]; simp only [g, hlam, mul_one_div]
        have e2 : rev v K c x i = lam * rev v K c x k := by
          simp only [rev, htl, hlam]; field_simp
        rw [hsplit, e1, e2]
        nlinarith [mul_le_mul_of_nonneg_right lam1 (sub_nonneg.2 htk)]
      · have htl : tail K x i = tail K x (K + 2) := tail_eq (K + 2) (by omega) le_rfl
          (fun j h1 _ hj => h ⟨j, hj, h1⟩)
        have : rev v K c x i = 0 := by rw [rev, htl]; simp [tail]
        rw [hsplit, τ_none _ h, this]; simp; linarith
    · have := Rv_add_le (v := v) (K := K) c y r
      rw [← hxry, Ry] at this; linarith
  have hcard : ((range (K + 2)).filter (fun j => 0 < r j ∧ c < v j)).card < n := by
    rw [← hn]
    refine card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
    · rw [mem_filter, mem_range] at hj
      exact (memS j).2 ⟨hj.1, lt_of_lt_of_le hj.2.1 (rle j), hj.2.2⟩
    · have := hsub hm
      rw [mem_filter] at this
      have hrm : r m = 0 := by
        have : t * e m = x m := by
          rw [ht]; exact div_mul_cancel₀ _ (ne_of_gt (epos m hm))
        simp only [r, y, this, sub_self]
      exact absurd this.2.1 (by rw [hrm]; exact lt_irrefl 0)
  obtain ⟨s, hs, hsR, hsz⟩ := ih _ hcard r rM rfl
  refine ⟨y :: s, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact yM
    · exact hs.1 z hz
  · rw [List.sum_cons, hs.2, ← hxry]
  · rw [List.map_cons, List.sum_cons, hsR, Ry, Rr]; ring
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨ylow, yle⟩
    · exact ⟨(hsz z hz).1, fun i => ((hsz z hz).2 i).trans (rle i)⟩

/-! ### The two seller costs `l < h` -/

variable (v K) in
/-- The assumptions on the costs: exactly the two top values exceed `h`. -/
structure Costs (l h : ℝ) : Prop where
  lh : l < h
  ha : h < v K
  low : ∀ j < K, v j ≤ h

section
variable {l h : ℝ}

/-- Pieces with no mass on `v K`, or none on `v (K+1)`, trade efficiently at cost `h`. -/
lemma Eff_h_of_zero (hv : StrictMono v) (H : Costs v K l h) {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i)
    (h0 : z K = 0 ∨ z (K + 1) = 0) : Eff v K h z := by
  have hab : v K < v (K + 1) := hv (by omega)
  have hb : h < v (K + 1) := H.ha.trans hab
  have low : ∀ i < K, rev v K h z i ≤ 0 := fun i hi =>
    mul_nonpos_of_nonpos_of_nonneg (by have := H.low i hi; linarith) (tail_nonneg hz _)
  refine Eff_of_Low hv hz hb ?_
  have nn := Rv_nonneg (K := K) (v := v) hz hb
  rcases h0 with h0 | h0
  · have top : rev v K h z (K + 1) = (v (K + 1) - h) * z (K + 1) := by rw [rev, tail_top]
    have top0 : 0 ≤ rev v K h z (K + 1) := by
      rw [top]; exact mul_nonneg (by linarith) (hz _)
    refine ⟨K + 1, by omega, le_antisymm (rev_le_Rv _ _ (by omega)) (Rv_le (fun i hi => ?_)), ?_⟩
    · rcases lt_trichotomy i K with h1 | rfl | h1
      · exact (low i h1).trans top0
      · rw [top, rev, tail_K, h0, zero_add]
        exact mul_le_mul_of_nonneg_right (by linarith) (hz _)
      · have : i = K + 1 := by omega
        rw [this]
    · intro j hj hjh
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with h1 | rfl
      · exact absurd (H.low j h1) (not_le.2 hjh)
      · exact h0
  · have mid : rev v K h z K = (v K - h) * z K := by rw [rev, tail_K, h0, add_zero]
    have mid0 : 0 ≤ rev v K h z K := by
      rw [mid]; exact mul_nonneg (by have := H.ha; linarith) (hz _)
    refine ⟨K, by omega, le_antisymm (rev_le_Rv _ _ (by omega)) (Rv_le (fun i hi => ?_)),
      fun j hj hjh => absurd (H.low j hj) (not_le.2 hjh)⟩
    rcases lt_trichotomy i K with h1 | rfl | h1
    · exact (low i h1).trans mid0
    · rfl
    · have : i = K + 1 := by omega
      rw [this, rev, tail_top, h0, mul_zero]; exact mid0

/-- Surplus available to a buyer facing cost `h`. -/
lemma Bv_h_le (hv : StrictMono v) (H : Costs v K l h) {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Bv v K h x ≤ if (v (K+1) - v K) * x (K+1) ≤ (v K - h) * x K
      then (v (K+1) - v K) * x (K+1) else 0 := by
  have hab : v K < v (K + 1) := hv (by omega)
  have hb : h < v (K + 1) := H.ha.trans hab
  have g0 : 0 ≤ (if (v (K+1) - v K) * x (K+1) ≤ (v K - h) * x K
      then (v (K+1) - v K) * x (K+1) else 0) := by
    split_ifs
    · exact mul_nonneg (by linarith) (hx _)
    · exact le_rfl
  refine sup'_le _ _ (fun i hi => ?_)
  rw [mem_filter, mem_range] at hi
  obtain ⟨hiN, hopt⟩ := hi
  have nn := Rv_nonneg (K := K) (v := v) hx hb
  have rK : (v K - h) * (x K + x (K+1)) ≤ Rv v K h x := by
    have := rev_le_Rv (v := v) (K := K) h x (i := K) (by omega)
    rwa [rev, tail_K] at this
  have rT : (v (K+1) - h) * x (K+1) ≤ Rv v K h x := by
    have := rev_le_Rv (v := v) (K := K) h x (i := K + 1) (by omega)
    rwa [rev, tail_top] at this
  rcases lt_trichotomy i K with h1 | h1 | h1
  · refine le_trans (le_of_eq ?_) g0
    have hvi := H.low i h1
    have R0 : Rv v K h x = 0 := by
      refine le_antisymm ?_ nn
      rw [← hopt]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (tail_nonneg hx _)
    refine sum_eq_zero (fun j hj => ?_)
    rw [mem_Ico] at hj
    rcases lt_or_eq_of_le hvi with hlt | heq
    · have ht : tail K x i = 0 := by
        refine le_antisymm ?_ (tail_nonneg hx i)
        by_contra hpos
        have : rev v K h x i < 0 := mul_neg_of_neg_of_pos (by linarith) (not_le.1 hpos)
        linarith
      rw [(sum_eq_zero_iff_of_nonneg (fun k _ => hx k)).1 ht j (mem_Ico.2 hj), zero_mul]
    · have hxK : x K = 0 ∧ x (K+1) = 0 := by
        have h2 : x K + x (K+1) ≤ 0 := by
          by_contra hpos
          have := mul_pos (show (0:ℝ) < v K - h by have := H.ha; linarith) (not_le.1 hpos)
          linarith
        have := hx K; have := hx (K+1)
        exact ⟨by linarith, by linarith⟩
      rcases lt_trichotomy j K with h2 | rfl | h2
      · have hvj := H.low j h2
        have : v i ≤ v j := hv.monotone hj.1
        rw [show v j - v i = 0 by linarith, mul_zero]
      · rw [hxK.1, zero_mul]
      · have : j = K + 1 := by omega
        rw [this, hxK.2, zero_mul]
  · subst h1
    have U : surplus v i x i = (v (i+1) - v i) * x (i+1) := by
      rw [surplus, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
      simp; ring
    have good : (v (i+1) - v i) * x (i+1) ≤ (v i - h) * x i := by
      have e : rev v i h x i = (v i - h) * (x i + x (i+1)) := by rw [rev, tail_K]
      rw [e] at hopt
      nlinarith
    rw [U, if_pos good]
  · have : i = K + 1 := by omega
    subst this
    refine le_trans (le_of_eq ?_) g0
    rw [surplus, sum_eq_sum_Ico_succ_bot (by omega)]
    simp

/-- The greedy market: it holds `al` on `v K`, `be` on `v (K+1)` and as much low-value mass as
leaves its optimal profit at cost `l` equal to the profit from the price `v K`. -/
lemma greedy (hv : StrictMono v) (H : Costs v K l h) {p : ℕ → ℝ} (hp : Mkt K p)
    {al be : ℝ} (al0 : 0 ≤ al) (be0 : 0 ≤ be) (hal : al ≤ p K) (hbe : be ≤ p (K+1)) :
    ∃ y : ℕ → ℝ, Mkt K y ∧ (∀ i, y i ≤ p i) ∧ y K = al ∧ y (K+1) = be ∧
      (∀ i < K, (v i - l) * tail K y i ≤ (v K - l) * (al + be)) ∧
      (∀ i < K + 1, l < v i →
        (v i - l) * (tail K p i - tail K y i) ≤ Rv v K l p - (v K - l) * (al + be)) := by
  set A := (v K - l) * (al + be) with hA
  have al_l : l < v K := H.lh.trans H.ha
  have A0 : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
  -- `T d` is the mass of the market at indices at least `K - d`
  let T : ℕ → ℝ := fun d => Nat.rec (al + be)
    (fun d S => if l < v (K - (d+1)) then min (S + p (K - (d+1))) (A / (v (K - (d+1)) - l))
      else S) d
  have T0 : T 0 = al + be := rfl
  have Ts : ∀ d, T (d+1) = if l < v (K - (d+1)) then
      min (T d + p (K - (d+1))) (A / (v (K - (d+1)) - l)) else T d := fun d => rfl
  have cap : ∀ d ≤ K, l < v (K - d) → T d ≤ A / (v (K - d) - l) := by
    intro d _ hl
    cases d with
    | zero =>
      rw [T0, Nat.sub_zero, le_div_iff₀ (by linarith), hA, mul_comm]
    | succ d => rw [Ts, if_pos hl]; exact min_le_right _ _
  have inc : ∀ d < K, T d ≤ T (d+1) ∧ T (d+1) ≤ T d + p (K - (d+1)) := by
    intro d hd
    rw [Ts]
    split_ifs with hl
    · have hmono : v (K - (d+1)) ≤ v (K - d) := hv.monotone (by omega)
      have h1 : T d ≤ A / (v (K - (d+1)) - l) :=
        (cap d hd.le (by linarith)).trans
          (div_le_div_of_nonneg_left A0 (by linarith) (by linarith))
      exact ⟨le_min (by linarith [hp.1 (K - (d+1))]) h1, min_le_left _ _⟩
    · exact ⟨le_rfl, by linarith [hp.1 (K - (d+1))]⟩
  let y : ℕ → ℝ := fun i => if i < K then T (K - i) - T (K - i - 1)
    else if i = K then al else if i = K + 1 then be else 0
  have yK : y K = al := by simp [y]
  have yT : y (K+1) = be := by simp [y]
  have ylow : ∀ i < K, y i = T (K - i) - T (K - i - 1) := fun i hi => if_pos hi
  have ybound : ∀ i < K, 0 ≤ y i ∧ y i ≤ p i := by
    intro i hi
    have := inc (K - i - 1) (by omega)
    rw [show K - i - 1 + 1 = K - i by omega, show K - (K - i) = i by omega] at this
    rw [ylow i hi]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have yrange : ∀ i, 0 ≤ y i ∧ y i ≤ p i := by
    intro i
    rcases lt_trichotomy i K with h1 | rfl | h1
    · exact ybound i h1
    · rw [yK]; exact ⟨al0, hal⟩
    · rcases eq_or_ne i (K+1) with rfl | h2
      · rw [yT]; exact ⟨be0, hbe⟩
      · have : y i = 0 := by
          simp only [y, if_neg (show ¬ i < K by omega), if_neg (show i ≠ K by omega), if_neg h2]
        rw [this]; exact ⟨le_rfl, hp.1 i⟩
  have yM : Mkt K y := ⟨fun i => (yrange i).1, fun i hi =>
    le_antisymm (hp.2 i hi ▸ (yrange i).2) (yrange i).1⟩
  have ytail : ∀ d ≤ K, tail K y (K - d) = T d := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.sub_zero, tail_K, yK, yT, T0]
    | succ d ihd =>
      intro hd
      rw [tail_succ y (by omega), show K - (d+1) + 1 = K - d by omega, ihd (by omega),
        ylow _ (by omega), show K - (K - (d+1)) = d + 1 by omega,
        show d + 1 - 1 = d by omega]
      ring
  have ytail' : ∀ i ≤ K, tail K y i = T (K - i) := by
    intro i hi
    have := ytail (K - i) (by omega)
    rwa [show K - (K - i) = i by omega] at this
  refine ⟨y, yM, fun i => (yrange i).2, yK, yT, ?_, ?_⟩
  · intro i hi
    rcases le_or_gt (v i) l with h1 | h1
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (tail_nonneg yM.1 _)).trans A0
    · rw [ytail' i hi.le]
      have := cap (K - i) (by omega) (by rwa [show K - (K - i) = i by omega])
      rw [show K - (K - i) = i by omega, le_div_iff₀ (by linarith), mul_comm] at this
      exact this
  · have revp : ∀ i < K + 2, (v i - l) * tail K p i ≤ Rv v K l p :=
      fun i hi => rev_le_Rv l p hi
    have base : (v K - l) * (tail K p K - tail K y K) ≤ Rv v K l p - A := by
      have := revp K (by omega)
      rw [tail_K y, yK, yT, hA]; linarith
    have key : ∀ d ≤ K, l < v (K - d) →
        (v (K - d) - l) * (tail K p (K - d) - T d) ≤ Rv v K l p - A := by
      intro d
      induction d with
      | zero => intro _ _; rw [Nat.sub_zero, T0]; rwa [tail_K y, yK, yT] at base
      | succ d ihd =>
        intro hd hl
        have hmono : v (K - (d+1)) ≤ v (K - d) := hv.monotone (by omega)
        have prev := ihd (by omega) (by linarith)
        have hsplit : tail K p (K - (d+1)) = p (K - (d+1)) + tail K p (K - d) := by
          rw [tail_succ p (by omega), show K - (d+1) + 1 = K - d by omega]
        have nonneg : 0 ≤ tail K p (K - d) - T d := by
          rw [← ytail d (by omega)]
          exact sub_nonneg.2 (sum_le_sum (fun j _ => (yrange j).2))
        rw [Ts, if_pos hl]
        rcases le_total (T d + p (K - (d+1))) (A / (v (K - (d+1)) - l)) with hm | hm
        · rw [min_eq_left hm, hsplit,
            show p (K - (d+1)) + tail K p (K - d) - (T d + p (K - (d+1)))
              = tail K p (K - d) - T d by ring]
          exact (mul_le_mul_of_nonneg_right (by linarith) nonneg).trans prev
        · rw [min_eq_right hm, mul_sub, mul_div_cancel₀ _ (ne_of_gt (by linarith))]
          have := revp (K - (d+1)) (by omega)
          linarith
    intro i hi hl
    have hiK : i ≤ K := by omega
    have := key (K - i) (by omega) (by rwa [show K - (K - i) = i by omega])
    rwa [show K - (K - i) = i by omega, ← ytail' i hiK] at this

variable (v K) in
/-- Total buyer surplus, seller profit of a segmentation at cost `c`. -/
noncomputable def sB (c : ℝ) (s : List (ℕ → ℝ)) : ℝ := (s.map (Bv v K c)).sum
variable (v K) in
noncomputable def sR (c : ℝ) (s : List (ℕ → ℝ)) : ℝ := (s.map (Rv v K c)).sum

lemma sum_of_eff {c : ℝ} {s : List (ℕ → ℝ)} (he : ∀ z ∈ s, Eff v K c z) :
    sB v K c s + sR v K c s = Wv v K c s.sum := by
  rw [Wv_sum, sB, sR, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left he)

/-- Splitting the top value `v K` of an equal-revenue segmentation into `v K` and `v (K+1)`
in the proportion that makes the seller with cost `h` indifferent. -/
lemma topsplit (hv : StrictMono v) (H : Costs v K l h) {y : ℕ → ℝ} (hy : Mkt K y)
    (hr : (v (K+1) - v K) * y (K+1) = (v K - h) * y K) :
    ∃ s, Seg K y s ∧ sR v K l s ≤ Rv v K l (fun i => if i < K then y i
        else if i = K then y K + y (K+1) else 0) ∧
      (∀ z ∈ s, Eff v K l z ∧ Eff v K h z) ∧ (v (K+1) - v K) * y (K+1) ≤ sB v K h s := by
  have hab : v K < v (K + 1) := hv (by omega)
  have al : l < v K := H.lh.trans H.ha
  have bl : l < v (K+1) := al.trans hab
  have bh : h < v (K+1) := H.ha.trans hab
  set y' : ℕ → ℝ := fun i => if i < K then y i else if i = K then y K + y (K+1) else 0 with hy'
  have y'M : Mkt K y' := by
    constructor
    · intro i
      simp only [hy']
      split_ifs
      · exact hy.1 i
      · exact add_nonneg (hy.1 _) (hy.1 _)
      · exact le_rfl
    · intro i hi
      simp only [hy', if_neg (show ¬ i < K by omega), if_neg (show i ≠ K by omega)]
  obtain ⟨s, hs, hR, hz⟩ := bbm hv bl _ y' y'M rfl
  -- share of `v (K+1)` in the top mass
  set r : ℝ := (v K - h) / (v (K+1) - h) with hrdef
  have r0 : 0 ≤ r := div_nonneg (by have := H.ha; linarith) (by linarith)
  have r1 : r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have rb : (v (K+1) - l) * r ≤ v K - l := by
    rw [hrdef, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 H.lh.le) (sub_nonneg.2 hab.le)]
  have rh : (v (K+1) - h) * r = v K - h := by
    rw [hrdef]; exact mul_div_cancel₀ _ (ne_of_gt (by linarith))
  let f : (ℕ → ℝ) → ℕ → ℝ := fun z i => if i < K then z i
    else if i = K then (1 - r) * z K else if i = K + 1 then r * z K else 0
  have fK : ∀ z, f z K = (1 - r) * z K := fun z => by simp [f]
  have fT : ∀ z, f z (K+1) = r * z K := fun z => by simp [f]
  have flow : ∀ z i, i < K → f z i = z i := fun z i hi => if_pos hi
  have fbig : ∀ z i, K + 2 ≤ i → f z i = 0 := fun z i hi => by
    simp only [f, if_neg (show ¬ i < K by omega), if_neg (show i ≠ K by omega),
      if_neg (show i ≠ K+1 by omega)]
  have fM : ∀ z, Mkt K z → Mkt K (f z) := by
    intro z hzM
    refine ⟨fun i => ?_, fbig z⟩
    simp only [f]
    split_ifs
    · exact hzM.1 i
    · exact mul_nonneg (by linarith) (hzM.1 _)
    · exact mul_nonneg r0 (hzM.1 _)
    · exact le_rfl
  have piece : ∀ z ∈ s, Rv v K l (f z) = Rv v K l z ∧ Eff v K l (f z) ∧ Eff v K h (f z) := by
    intro z hzs
    have hzM := hs.1 z hzs
    have z_top : z (K+1) = 0 := by
      have := (hz z hzs).2 (K+1)
      simp only [hy', if_neg (show ¬ K+1 < K by omega), if_neg (show K+1 ≠ K by omega)] at this
      exact le_antisymm this (hzM.1 _)
    have tK : tail K (f z) K = z K := by rw [tail_K, fK, fT]; ring
    have tz : tail K z K = z K := by rw [tail_K, z_top, add_zero]
    have tl : ∀ i ≤ K, tail K (f z) i = tail K z i := by
      intro i hi
      have key : ∀ d i, i + d = K → tail K (f z) i = tail K z i := by
        intro d
        induction d with
        | zero =>
          intro i hd
          have : i = K := by omega
          rw [this, tK, tz]
        | succ d ihd =>
          intro i hd
          rw [tail_succ (f z) (by omega), tail_succ z (by omega), ihd (i+1) (by omega),
            flow z i (by omega)]
      exact key (K - i) i (by omega)
    have rv : ∀ i ≤ K, rev v K l (f z) i = rev v K l z i := fun i hi => by
      rw [rev, rev, tl i hi]
    have top : rev v K l (f z) (K+1) ≤ rev v K l z K := by
      rw [rev, rev, tail_top, fT, tz, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right rb (hzM.1 _)
    have RR : Rv v K l (f z) = Rv v K l z := by
      refine le_antisymm (Rv_le (fun i hi => ?_)) (Rv_le (fun i hi => ?_))
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
        · rw [rv i (by omega)]; exact rev_le_Rv _ _ hi
        · exact top.trans (rev_le_Rv _ _ (by omega))
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
        · rw [← rv i (by omega)]; exact rev_le_Rv _ _ hi
        · rw [rev, tail_top, z_top, mul_zero]
          exact Rv_nonneg (fM z hzM).1 bl
    have lowl : Low v K l (f z) := by
      obtain ⟨i, hi, hopt, hlow⟩ := (hz z hzs).1
      have zlow : ∀ j < i, j ≤ K → l < v j → f z j = 0 := by
        intro j hj hjK hjl
        rcases lt_or_eq_of_le hjK with h1 | rfl
        · rw [flow z j h1]; exact hlow j hj hjl
        · rw [fK, hlow _ hj hjl, mul_zero]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · exact ⟨i, hi, by rw [rv i (by omega), hopt, RR],
          fun j hj hjl => zlow j hj (by omega) hjl⟩
      · have zK : z K = 0 := hlow K (by omega) al
        refine ⟨i, hi, ?_, fun j hj hjl => zlow j hj (by omega) hjl⟩
        rw [RR, ← hopt, h1, rev, rev, tail_top, tail_top, fT, zK, z_top, mul_zero]
    have lowh : Low v K h (f z) := by
      have e : rev v K h (f z) K = (v K - h) * z K := by rw [rev, tK]
      have e0 : 0 ≤ rev v K h (f z) K := by
        rw [e]; exact mul_nonneg (by have := H.ha; linarith) (hzM.1 _)
      refine ⟨K, by omega, le_antisymm (rev_le_Rv _ _ (by omega)) (Rv_le (fun i hi => ?_)),
        fun j hj hjh => absurd (H.low j hj) (not_le.2 hjh)⟩
      rcases lt_trichotomy i K with h1 | rfl | h1
      · refine le_trans ?_ e0
        exact mul_nonpos_of_nonpos_of_nonneg (by have := H.low i h1; linarith)
          (tail_nonneg (fM z hzM).1 _)
      · rfl
      · have : i = K + 1 := by omega
        rw [this, rev, tail_top, fT, e, ← mul_assoc, rh]
    exact ⟨RR, Eff_of_Low hv (fM z hzM).1 bl lowl, Eff_of_Low hv (fM z hzM).1 bh lowh⟩
  have surplus_h : ∀ z ∈ s, (v (K+1) - v K) * f z (K+1) ≤ Bv v K h (f z) := by
    intro z hzs
    have hzM := hs.1 z hzs
    have tK : tail K (f z) K = z K := by rw [tail_K, fK, fT]; ring
    have e : rev v K h (f z) K = (v K - h) * z K := by rw [rev, tK]
    have opt : rev v K h (f z) K = Rv v K h (f z) := by
      refine le_antisymm (rev_le_Rv _ _ (by omega)) (Rv_le (fun i hi => ?_))
      have e0 : 0 ≤ rev v K h (f z) K := by
        rw [e]; exact mul_nonneg (by have := H.ha; linarith) (hzM.1 _)
      rcases lt_trichotomy i K with h1 | rfl | h1
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by have := H.low i h1; linarith)
          (tail_nonneg (fM z hzM).1 _)) e0
      · rfl
      · have : i = K + 1 := by omega
        rw [this, rev, tail_top, fT, e, ← mul_assoc, rh]
    refine le_trans (le_of_eq ?_) (surplus_le_Bv (by omega) opt)
    rw [surplus, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
    simp; ring
  have sumz : ∀ i, (s.map (fun z => z i)).sum = y' i := by
    intro i
    have h1 := sum_apply_list i s
    rw [hs.2] at h1
    exact h1.symm
  have ry : r * (y K + y (K+1)) = y (K+1) := by
    rw [hrdef, div_mul_eq_mul_div, div_eq_iff (ne_of_gt (by linarith))]
    linear_combination -hr
  have y'K : y' K = y K + y (K+1) := by simp [hy']
  have fsum : (s.map f).sum = y := by
    funext i
    have h1 := sum_apply_list i (s.map f)
    rw [List.map_map] at h1
    rw [h1]
    rcases lt_trichotomy i K with h2 | h2 | h2
    · have : (fun z => z i) ∘ f = fun z => z i := funext (fun z => flow z i h2)
      rw [this, sumz]; simp [hy', h2]
    · rw [h2]
      have : (fun z => z K) ∘ f = fun z => (1 - r) * z K := funext (fun z => fK z)
      rw [this, List.sum_map_mul_left, sumz, y'K]
      linear_combination -ry
    · rcases eq_or_ne i (K+1) with h3 | h3
      · rw [h3]
        have : (fun z => z (K+1)) ∘ f = fun z => r * z K := funext (fun z => fT z)
        rw [this, List.sum_map_mul_left, sumz, y'K, ry]
      · have : (fun z => z i) ∘ f = fun _ => (0:ℝ) := funext (fun z => fbig z i (by omega))
        rw [this, hy.2 i (by omega)]; simp
  refine ⟨s.map f, ⟨?_, fsum⟩, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hw
    exact fM z (hs.1 z hz')
  · rw [← hR, sR, List.map_map]
    exact le_of_eq (congrArg List.sum (List.map_congr_left (fun z hz' => (piece z hz').1)))
  · intro w hw
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hw
    exact (piece z hz').2
  · have h1 : ((s.map f).map (fun w => (v (K+1) - v K) * w (K+1))).sum
        ≤ sB v K h (s.map f) := by
      rw [sB]
      refine List.sum_le_sum (fun w hw => ?_)
      obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hw
      exact surplus_h z hz'
    refine le_trans (le_of_eq ?_) h1
    rw [List.sum_map_mul_left]
    have h2 := sum_apply_list (K+1) (s.map f)
    rw [fsum] at h2
    rw [h2]

/-- The segmentation `E(al)` of the paper proof. -/
lemma build (hv : StrictMono v) (H : Costs v K l h) {p : ℕ → ℝ} (hp : Mkt K p)
    {al be : ℝ} (al0 : 0 ≤ al) (be0 : 0 ≤ be) (hal : al ≤ p K) (hbe : be ≤ p (K+1))
    (hr : (v (K+1) - v K) * be = (v K - h) * al) :
    ∃ s, Seg K p s ∧ (∀ z ∈ s, Eff v K l z) ∧ (v K - h) * al ≤ sB v K h s ∧
      sR v K l s ≤ max ((v (K+1) - l) * p (K+1) + (h - l) * al) (Rv v K l p) ∧
      ((al = p K ∨ be = p (K+1)) → ∀ z ∈ s, Eff v K h z) := by
  have hab : v K < v (K + 1) := hv (by omega)
  have al_l : l < v K := H.lh.trans H.ha
  have bl : l < v (K+1) := al_l.trans hab
  obtain ⟨y, yM, yle, yK, yT, ycap, wcap⟩ := greedy hv H hp al0 be0 hal hbe
  set A := (v K - l) * (al + be) with hA
  have A0 : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
  obtain ⟨s1, hs1, hR1, he1, hG1⟩ := topsplit hv H yM (by rw [yK, yT]; exact hr)
  set w : ℕ → ℝ := fun i => p i - y i with hw
  have wM : Mkt K w := ⟨fun i => sub_nonneg.2 (yle i), fun i hi => by
    simp only [hw, hp.2 i hi, yM.2 i hi, sub_self]⟩
  obtain ⟨s2, hs2, hR2, hz2⟩ := bbm hv bl _ w wM rfl
  have R1 : sR v K l s1 ≤ A := by
    refine hR1.trans (Rv_le (fun i hi => ?_))
    set y' : ℕ → ℝ := fun i => if i < K then y i
      else if i = K then y K + y (K+1) else 0 with hy'
    have t0 : tail K y' (K+1) = 0 := by
      rw [tail_top]
      simp only [hy', if_neg (show ¬ K+1 < K by omega), if_neg (show K+1 ≠ K by omega)]
    have tK : tail K y' K = tail K y K := by
      rw [tail_succ y' (by omega), t0, tail_K, add_zero]; simp [hy']
    have tl : ∀ i ≤ K, tail K y' i = tail K y i := by
      intro i hi
      have key : ∀ d i, i + d = K → tail K y' i = tail K y i := by
        intro d
        induction d with
        | zero =>
          intro i hd
          have : i = K := by omega
          rw [this, tK]
        | succ d ihd =>
          intro i hd
          rw [tail_succ y' (by omega), tail_succ y (by omega), ihd (i+1) (by omega)]
          simp only [hy', if_pos (show i < K by omega)]
      exact key (K - i) i (by omega)
    rcases lt_trichotomy i K with h1 | h1 | h1
    · rw [rev, tl i h1.le]; exact ycap i h1
    · rw [h1, rev, tl K le_rfl, tail_K, yK, yT]
    · have : i = K + 1 := by omega
      rw [this, rev, t0, mul_zero]; exact A0
  have R2 : sR v K l s2 ≤ max ((v (K+1) - l) * (p (K+1) - be)) (Rv v K l p - A) := by
    rw [sR, hR2]
    refine Rv_le (fun i hi => ?_)
    have tw : tail K w i = tail K p i - tail K y i := by simp [tail, hw, sum_sub_distrib]
    have AR : A ≤ Rv v K l p := by
      refine le_trans ?_ (rev_le_Rv l p (i := K) (by omega))
      rw [rev, tail_K, hA]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · refine le_trans ?_ (le_max_right _ _)
      rcases le_or_gt (v i) l with h2 | h2
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (tail_nonneg wM.1 _)).trans
          (sub_nonneg.2 AR)
      · rw [rev, tw]; exact wcap i h1 h2
    · refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [h1, rev, tail_top]; simp only [hw, yT]
  have hseg : Seg K p (s1 ++ s2) := by
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases List.mem_append.1 hz with h1 | h1
      · exact hs1.1 z h1
      · exact hs2.1 z h1
    · rw [List.sum_append, hs1.2, hs2.2]; funext i; simp [hw]
  have el2 : ∀ z ∈ s2, Eff v K l z := fun z hz =>
    Eff_of_Low hv (hs2.1 z hz).1 bl (hz2 z hz).1
  refine ⟨s1 ++ s2, hseg, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.1 hz with h1 | h1
    · exact (he1 z h1).1
    · exact el2 z h1
  · have B2 : 0 ≤ sB v K h s2 := by
      refine List.sum_nonneg (fun b hb => ?_)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
      obtain ⟨i, hi⟩ := exists_opt v K h z
      rw [mem_filter, mem_range] at hi
      refine le_trans (sum_nonneg (fun j hj => ?_)) (surplus_le_Bv hi.1 hi.2)
      exact mul_nonneg ((hs2.1 z hz).1 j) (sub_nonneg.2 (hv.monotone (mem_Ico.1 hj).1))
    have : sB v K h (s1 ++ s2) = sB v K h s1 + sB v K h s2 := by simp [sB]
    rw [this, ← hr, ← yT]; linarith
  · have e : sR v K l (s1 ++ s2) = sR v K l s1 + sR v K l s2 := by simp [sR]
    have id : A + (v (K+1) - l) * (p (K+1) - be)
        = (v (K+1) - l) * p (K+1) + (h - l) * al := by
      rw [hA]; linear_combination -hr
    rw [e]
    rcases le_total ((v (K+1) - l) * (p (K+1) - be)) (Rv v K l p - A) with h1 | h1
    · rw [max_eq_right h1] at R2
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [max_eq_left h1] at R2
      exact le_trans (by linarith) (le_max_left _ _)
  · intro hcase z hz
    rcases List.mem_append.1 hz with h1 | h1
    · exact (he1 z h1).2
    · have zw := (hz2 z h1).2
      have zM := hs2.1 z h1
      refine Eff_h_of_zero hv H zM.1 ?_
      rcases hcase with hc | hc
      · left
        refine le_antisymm ((zw K).trans (le_of_eq ?_)) (zM.1 _)
        simp only [hw, yK, hc, sub_self]
      · right
        refine le_antisymm ((zw (K+1)).trans (le_of_eq ?_)) (zM.1 _)
        simp only [hw, yT, hc, sub_self]

/-! ### The communication game -/

variable (v K) in
/-- Bob's value when Sally's cost is `h` with probability `q` and he sends the segmentation. -/
noncomputable def bob (l h q : ℝ) (s : List (ℕ → ℝ)) : ℝ := (1 - q) * sB v K l s + q * sB v K h s
variable (v K) in
noncomputable def sally (l h q : ℝ) (s : List (ℕ → ℝ)) : ℝ :=
  (1 - q) * sR v K l s + q * sR v K h s
variable (v K) in
/-- Efficient total surplus at prior `p` and belief `q`. -/
noncomputable def welfare (l h q : ℝ) (p : ℕ → ℝ) : ℝ := (1 - q) * Wv v K l p + q * Wv v K h p
variable (v K) in
/-- `s` is a best segmentation of `p` for Bob at belief `q`. -/
def BobOpt (l h : ℝ) (p : ℕ → ℝ) (q : ℝ) (s : List (ℕ → ℝ)) : Prop :=
  Seg K p s ∧ ∀ t, Seg K p t → bob v K l h q t ≤ bob v K l h q s
variable (v K) in
/-- Trade after the segmentation is efficient for every cost of positive probability. -/
def EffAt (l h q : ℝ) (s : List (ℕ → ℝ)) : Prop :=
  ∀ z ∈ s, (q < 1 → Eff v K l z) ∧ (0 < q → Eff v K h z)

lemma value_le (hv : StrictMono v) {p : ℕ → ℝ} {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    {s : List (ℕ → ℝ)} (hs : Seg K p s) :
    bob v K l h q s + sally v K l h q s ≤ welfare v K l h q p := by
  have key : ∀ c, sB v K c s + sR v K c s ≤ Wv v K c p := by
    intro c
    rw [← hs.2, Wv_sum, sB, sR, ← List.sum_map_add]
    exact List.sum_le_sum (fun z hz => Bv_add_Rv_le c (hs.1 z hz).1)
  have h1 := mul_le_mul_of_nonneg_left (key l) (sub_nonneg.2 q1)
  have h2 := mul_le_mul_of_nonneg_left (key h) q0
  unfold bob sally welfare; linarith

lemma value_eq {p : ℕ → ℝ} {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    {s : List (ℕ → ℝ)} (hs : Seg K p s) (he : EffAt v K l h q s) :
    bob v K l h q s + sally v K l h q s = welfare v K l h q p := by
  have h1 : (1 - q) * (sB v K l s + sR v K l s) = (1 - q) * Wv v K l p := by
    rcases lt_or_eq_of_le q1 with h | h
    · rw [sum_of_eff (fun z hz => (he z hz).1 h), hs.2]
    · rw [h]; ring
  have h2 : q * (sB v K h s + sR v K h s) = q * Wv v K h p := by
    rcases lt_or_eq_of_le q0 with h' | h'
    · rw [sum_of_eff (fun z hz => (he z hz).2 h'), hs.2]
    · rw [← h']; ring
  unfold bob sally welfare; linarith

lemma effAt_of_eq (hv : StrictMono v) {p : ℕ → ℝ} {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    {s : List (ℕ → ℝ)} (hs : Seg K p s)
    (heq : bob v K l h q s + sally v K l h q s = welfare v K l h q p) :
    EffAt v K l h q s := by
  have le : ∀ c, ∀ z ∈ s, Bv v K c z + Rv v K c z ≤ Wv v K c z :=
    fun c z hz => Bv_add_Rv_le c (hs.1 z hz).1
  have tot : ∀ c, sB v K c s + sR v K c s = (s.map (fun z => Bv v K c z + Rv v K c z)).sum :=
    fun c => by rw [sB, sR, ← List.sum_map_add]
  have totW : ∀ c, Wv v K c p = (s.map (Wv v K c)).sum := fun c => by rw [← hs.2, Wv_sum]
  have all : ∀ c, sB v K c s + sR v K c s = Wv v K c p → ∀ z ∈ s, Eff v K c z := by
    intro c hc z hz
    refine le_antisymm (le c z hz) (not_lt.1 (fun hlt => ?_))
    have := List.sum_lt_sum _ _ (le c) ⟨z, hz, hlt⟩
    rw [← tot, ← totW] at this
    linarith
  have leT : ∀ c, sB v K c s + sR v K c s ≤ Wv v K c p := fun c => by
    rw [tot, totW]; exact List.sum_le_sum (le c)
  have h1 := mul_le_mul_of_nonneg_left (leT l) (sub_nonneg.2 q1)
  have h2 := mul_le_mul_of_nonneg_left (leT h) q0
  unfold bob sally welfare at heq
  intro z hz
  refine ⟨fun hq => all l ?_ z hz, fun hq => all h ?_ z hz⟩
  · refine le_antisymm (leT l) (le_of_mul_le_mul_left ?_ (sub_pos.2 hq))
    linarith
  · refine le_antisymm (leT h) (le_of_mul_le_mul_left ?_ hq)
    linarith

/-- The bound on Bob's value at the critical belief `q* = (h - l) / (v K - l)`. -/
lemma critical (hv : StrictMono v) (H : Costs v K l h) {p : ℕ → ℝ} {m : ℝ}
    (hm : ∀ G, G ≤ (v K - h) * p K → G ≤ (v (K+1) - v K) * p (K+1) → G ≤ (v K - h) * m)
    {t : List (ℕ → ℝ)} (ht : Seg K p t) :
    (v K - h) * sB v K l t + (h - l) * sB v K h t ≤
      (v K - h) * (Wv v K l p - max ((v (K+1) - l) * p (K+1)) (Rv v K l p - (h - l) * m)) := by
  have hab : v K < v (K + 1) := hv (by omega)
  have al : l < v K := H.lh.trans H.ha
  have bh : h < v (K+1) := H.ha.trans hab
  have d0 : 0 < v K - h := by have := H.ha; linarith
  have e0 : 0 ≤ h - l := by have := H.lh; linarith
  let g : (ℕ → ℝ) → ℝ := fun x => if (v (K+1) - v K) * x (K+1) ≤ (v K - h) * x K
    then (v (K+1) - v K) * x (K+1) else 0
  have gprop : ∀ x, (∀ i, 0 ≤ x i) → g x ≤ (v K - h) * x K ∧ g x ≤ (v (K+1) - v K) * x (K+1) ∧
      (v K - h) * ((v (K+1) - l) * x (K+1)) + (h - l) * g x ≤ (v K - h) * Rv v K l x := by
    intro x hx
    have r1 : (v K - l) * (x K + x (K+1)) ≤ Rv v K l x := by
      have := rev_le_Rv (v := v) (K := K) l x (i := K) (by omega)
      rwa [rev, tail_K] at this
    have r2 : (v (K+1) - l) * x (K+1) ≤ Rv v K l x := by
      have := rev_le_Rv (v := v) (K := K) l x (i := K + 1) (by omega)
      rwa [rev, tail_top] at this
    have n1 : 0 ≤ (v K - h) * x K := mul_nonneg d0.le (hx _)
    have n2 : 0 ≤ (v (K+1) - v K) * x (K+1) := mul_nonneg (by linarith) (hx _)
    by_cases c : (v (K+1) - v K) * x (K+1) ≤ (v K - h) * x K
    · have : g x = (v (K+1) - v K) * x (K+1) := if_pos c
      rw [this]
      refine ⟨c, le_rfl, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left r1 d0.le,
        mul_le_mul_of_nonneg_left c (sub_nonneg.2 al.le)]
    · have : g x = 0 := if_neg c
      rw [this]
      exact ⟨n1, n2, by simpa using mul_le_mul_of_nonneg_left r2 d0.le⟩
  have sumx : ∀ i, (t.map (fun x => x i)).sum = p i := by
    intro i
    have h1 := sum_apply_list i t
    rw [ht.2] at h1
    exact h1.symm
  set G := (t.map g).sum with hG
  have G1 : G ≤ (v K - h) * p K := by
    rw [← sumx K, ← List.sum_map_mul_left]
    exact List.sum_le_sum (fun x hx => (gprop x (ht.1 x hx).1).1)
  have G2 : G ≤ (v (K+1) - v K) * p (K+1) := by
    rw [← sumx (K+1), ← List.sum_map_mul_left]
    exact List.sum_le_sum (fun x hx => (gprop x (ht.1 x hx).1).2.1)
  have Gm := hm G G1 G2
  have Bh : sB v K h t ≤ G :=
    List.sum_le_sum (fun x hx => Bv_h_le hv H (ht.1 x hx).1)
  have Bl : sB v K l t ≤ Wv v K l p - sR v K l t := by
    have : sB v K l t + sR v K l t ≤ Wv v K l p := by
      rw [← ht.2, Wv_sum, sB, sR, ← List.sum_map_add]
      exact List.sum_le_sum (fun z hz => Bv_add_Rv_le l (ht.1 z hz).1)
    linarith
  have Rs1 : Rv v K l p ≤ sR v K l t := by
    have := Rv_sum_le (v := v) (K := K) l t
    rwa [ht.2] at this
  have Rs2 : (v K - h) * ((v (K+1) - l) * p (K+1)) + (h - l) * G ≤ (v K - h) * sR v K l t := by
    have := List.sum_le_sum (l := t)
      (f := fun x => (v K - h) * ((v (K+1) - l) * x (K+1)) + (h - l) * g x)
      (g := fun x => (v K - h) * Rv v K l x) (fun x hx => (gprop x (ht.1 x hx).1).2.2)
    rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
      List.sum_map_mul_left, List.sum_map_mul_left, sumx] at this
    exact this
  have h1 := mul_le_mul_of_nonneg_left Bl d0.le
  have h2 := mul_le_mul_of_nonneg_left Bh e0
  rcases le_total ((v (K+1) - l) * p (K+1)) (Rv v K l p - (h - l) * m) with c | c
  · rw [max_eq_right c]
    have h3 := mul_le_mul_of_nonneg_left Rs1 d0.le
    have h4 := mul_le_mul_of_nonneg_left Gm e0
    nlinarith
  · rw [max_eq_left c]
    nlinarith

/-- Core statement: two segmentations that are optimal for Bob on `[0, q*]` and on `[q*, 1]`,
with efficient trade at the ends. -/
lemma core (hv : StrictMono v) (H : Costs v K l h) {p : ℕ → ℝ} (hp : Mkt K p) :
    ∃ qs E0 E1, 0 < qs ∧ qs < 1 ∧
      (∀ q, 0 ≤ q → q ≤ qs → BobOpt v K l h p q E0) ∧
      (∀ q, qs ≤ q → q ≤ 1 → BobOpt v K l h p q E1) ∧
      EffAt v K l h 0 E0 ∧ (∀ q, 0 ≤ q → q ≤ 1 → EffAt v K l h q E1) := by
  have hab : v K < v (K + 1) := hv (by omega)
  have al_l : l < v K := H.lh.trans H.ha
  have bl : l < v (K+1) := al_l.trans hab
  have bh : h < v (K+1) := H.ha.trans hab
  have d0 : 0 < v K - h := by have := H.ha; linarith
  have e0 : 0 < h - l := by have := H.lh; linarith
  have c0 : 0 < v (K+1) - v K := by linarith
  have D0 : 0 < v K - l := by linarith
  set W := Wv v K l p with hW
  set R := Rv v K l p with hR
  set C := (v (K+1) - l) * p (K+1) with hC
  have CR : C ≤ R := by
    have := rev_le_Rv (v := v) (K := K) l p (i := K + 1) (by omega)
    rwa [rev, tail_top] at this
  set m := min (p K) ((v (K+1) - v K) * p (K+1) / (v K - h)) with hm
  have m0 : 0 ≤ m := le_min (hp.1 _) (div_nonneg (mul_nonneg c0.le (hp.1 _)) d0.le)
  set be : ℝ → ℝ := fun al => (v K - h) * al / (v (K+1) - v K) with hbe
  have betas : ∀ al, 0 ≤ al → al ≤ m → 0 ≤ be al ∧ al ≤ p K ∧ be al ≤ p (K+1) ∧
      (v (K+1) - v K) * be al = (v K - h) * al := by
    intro al a0 am
    have h1 : al ≤ (v (K+1) - v K) * p (K+1) / (v K - h) := am.trans (min_le_right _ _)
    rw [le_div_iff₀ d0] at h1
    refine ⟨div_nonneg (mul_nonneg d0.le a0) c0.le, am.trans (min_le_left _ _), ?_, ?_⟩
    · simp only [hbe]; rw [div_le_iff₀ c0]; linarith
    · simp only [hbe]; exact mul_div_cancel₀ _ c0.ne'
  set al0 := min m ((R - C) / (h - l)) with hal0
  have al00 : 0 ≤ al0 := le_min m0 (div_nonneg (by linarith) e0.le)
  obtain ⟨b1, b2, b3, b4⟩ := betas al0 al00 (min_le_left _ _)
  obtain ⟨E0, s0, el0, G0, R0, _⟩ := build hv H hp al00 b1 b2 b3 b4
  obtain ⟨c1, c2, c3, c4⟩ := betas m m0 le_rfl
  obtain ⟨E1, s1, el1, G1, R1, eh1⟩ := build hv H hp m0 c1 c2 c3 c4
  have full : m = p K ∨ be m = p (K+1) := by
    rcases le_total (p K) ((v (K+1) - v K) * p (K+1) / (v K - h)) with c | c
    · left; rw [hm, min_eq_left c]
    · right
      have : m = (v (K+1) - v K) * p (K+1) / (v K - h) := by rw [hm, min_eq_right c]
      simp only [hbe, this]
      rw [mul_div_cancel₀ _ d0.ne', mul_div_cancel_left₀ _ c0.ne']
  have eh := eh1 full
  have Gm : ∀ G, G ≤ (v K - h) * p K → G ≤ (v (K+1) - v K) * p (K+1) → G ≤ (v K - h) * m := by
    intro G h1 h2
    rcases le_total (p K) ((v (K+1) - v K) * p (K+1) / (v K - h)) with c | c
    · rwa [hm, min_eq_left c]
    · rw [hm, min_eq_right c, mul_div_cancel₀ _ d0.ne']; exact h2
  have BR : ∀ (s : List (ℕ → ℝ)), Seg K p s → (∀ z ∈ s, Eff v K l z) →
      sB v K l s = W - sR v K l s := by
    intro s hs he
    have := sum_of_eff he
    rw [hs.2] at this; linarith
  have Blmax : ∀ t, Seg K p t → sB v K l t ≤ W - R := by
    intro t ht
    have : sB v K l t + sR v K l t ≤ W := by
      rw [hW, ← ht.2, Wv_sum, sB, sR, ← List.sum_map_add]
      exact List.sum_le_sum (fun z hz => Bv_add_Rv_le l (ht.1 z hz).1)
    have h2 := Rv_sum_le (v := v) (K := K) l t
    rw [ht.2] at h2
    unfold sR at this; linarith
  have Bhmax : ∀ t, Seg K p t → sB v K h t ≤ (v K - h) * m := by
    intro t ht
    have h1 : sB v K h t ≤ (t.map (fun x => (v K - h) * x K)).sum := by
      refine List.sum_le_sum (fun x hx => (Bv_h_le hv H (ht.1 x hx).1).trans ?_)
      split_ifs with c
      · exact c
      · exact mul_nonneg d0.le ((ht.1 x hx).1 _)
    have h2 : sB v K h t ≤ (t.map (fun x => (v (K+1) - v K) * x (K+1))).sum := by
      refine List.sum_le_sum (fun x hx => (Bv_h_le hv H (ht.1 x hx).1).trans ?_)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg c0.le ((ht.1 x hx).1 _)
    have sumx : ∀ i, (t.map (fun x => x i)).sum = p i := by
      intro i
      have h1 := sum_apply_list i t
      rw [ht.2] at h1
      exact h1.symm
    rw [List.sum_map_mul_left, sumx] at h1 h2
    exact Gm _ h1 h2
  have al0e : (h - l) * al0 ≤ R - C := by
    have : al0 ≤ (R - C) / (h - l) := min_le_right _ _
    rw [le_div_iff₀ e0] at this; linarith
  -- `E0` maximises the surplus against cost `l`
  have B0 : sB v K l E0 = W - R := by
    have h1 : sR v K l E0 ≤ R := R0.trans (max_le (by linarith) le_rfl)
    have h2 := Blmax E0 s0
    rw [BR E0 s0 el0] at h2 ⊢; linarith
  set Q := max C (R - (h - l) * m) with hQ
  have Q0 : R - (h - l) * al0 = Q := by
    rcases le_total m ((R - C) / (h - l)) with c | c
    · have h1 : al0 = m := min_eq_left c
      rw [le_div_iff₀ e0] at c
      rw [h1, hQ, max_eq_right (by linarith)]
    · have h1 : al0 = (R - C) / (h - l) := min_eq_right c
      have h2 : (h - l) * al0 = R - C := by rw [h1]; exact mul_div_cancel₀ _ e0.ne'
      have h3 := mul_le_mul_of_nonneg_left (show al0 ≤ m from min_le_left _ _) e0.le
      rw [hQ, max_eq_left (by linarith), h2]; ring
  have Q1 : max (C + (h - l) * m) R = Q + (h - l) * m := by
    rw [hQ, ← max_add_add_right]; congr 1; ring
  have crit : ∀ t, Seg K p t →
      (v K - h) * sB v K l t + (h - l) * sB v K h t ≤ (v K - h) * (W - Q) :=
    fun t ht => critical hv H Gm ht
  have val0 : (v K - h) * (W - Q) ≤ (v K - h) * sB v K l E0 + (h - l) * sB v K h E0 := by
    rw [B0, ← Q0]
    have := mul_le_mul_of_nonneg_left G0 e0.le
    nlinarith
  have val1 : (v K - h) * (W - Q) ≤ (v K - h) * sB v K l E1 + (h - l) * sB v K h E1 := by
    have h1 : sR v K l E1 ≤ Q + (h - l) * m := Q1 ▸ R1
    rw [BR E1 s1 el1]
    have h2 := mul_le_mul_of_nonneg_left G1 e0.le
    have h3 := mul_le_mul_of_nonneg_left h1 d0.le
    nlinarith
  set qs := (h - l) / (v K - l) with hqs
  have qs0 : 0 < qs := div_pos e0 D0
  have qs1 : qs < 1 := (div_lt_one D0).2 (by have := H.ha; linarith)
  have qsD : qs * (v K - l) = h - l := by rw [hqs]; exact div_mul_cancel₀ _ D0.ne'
  have bobqs : ∀ t, bob v K l h qs t * (v K - l)
      = (v K - h) * sB v K l t + (h - l) * sB v K h t := by
    intro t
    unfold bob
    linear_combination (sB v K h t - sB v K l t) * qsD
  have opt_qs : ∀ E : List (ℕ → ℝ),
      (v K - h) * (W - Q) ≤ (v K - h) * sB v K l E + (h - l) * sB v K h E →
      ∀ t, Seg K p t → bob v K l h qs t ≤ bob v K l h qs E := by
    intro E hE t ht
    refine le_of_mul_le_mul_right ?_ D0
    rw [bobqs, bobqs]
    exact (crit t ht).trans hE
  -- a fixed segmentation has a value affine in the belief
  have interp : ∀ (a b q : ℝ) (t E : List (ℕ → ℝ)), a < b → a ≤ q → q ≤ b →
      bob v K l h a t ≤ bob v K l h a E → bob v K l h b t ≤ bob v K l h b E →
      bob v K l h q t ≤ bob v K l h q E := by
    intro a b q t E ab aq qb h1 h2
    have id : ∀ s : List (ℕ → ℝ), (b - a) * bob v K l h q s
        = (b - q) * bob v K l h a s + (q - a) * bob v K l h b s := by
      intro s; unfold bob; ring
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 ab)
    rw [id, id]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
      (mul_le_mul_of_nonneg_left h2 (by linarith))
  refine ⟨qs, E0, E1, qs0, qs1, ?_, ?_, ?_, ?_⟩
  · intro q q0 qq
    refine ⟨s0, fun t ht => interp 0 qs q t E0 qs0 q0 qq ?_ (opt_qs E0 val0 t ht)⟩
    simp only [bob, sub_zero, one_mul, zero_mul, add_zero]
    rw [B0]; exact Blmax t ht
  · intro q qq q1
    refine ⟨s1, fun t ht => interp qs 1 q t E1 qs1 qq q1 (opt_qs E1 val1 t ht) ?_⟩
    simp only [bob, sub_self, zero_mul, zero_add, one_mul]
    exact (Bhmax t ht).trans G1
  · intro z hz
    exact ⟨fun _ => el0 z hz, fun c => absurd c (lt_irrefl 0)⟩
  · intro q _ _ z hz
    exact ⟨fun _ => el1 z hz, fun _ => eh z hz⟩

/-- **Two rounds suffice.** Buyer values `v 0 < ... < v (K+1)` (any number), seller costs
`l < h` with exactly two buyer values above `h`, any buyer prior `p`, any probability `q` of the
high cost. There are beliefs `q0`, `q1` averaging to `q` (Sally's message, probability `t` on `q1`)
and best replies `s0`, `s1` of Bob such that trade is efficient; Sally can do no better with any
message, and every optimal message of Sally followed by best replies of Bob gives efficient trade.
Neither player loses by the communication. -/
theorem two_rounds_suffice (hv : StrictMono v) (H : Costs v K l h) {p : ℕ → ℝ} (hp : Mkt K p)
    {q : ℝ} (q0' : 0 ≤ q) (q1' : q ≤ 1) :
    ∃ (t q0 q1 : ℝ) (s0 s1 : List (ℕ → ℝ)),
      0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ q0 ∧ q0 ≤ 1 ∧ 0 ≤ q1 ∧ q1 ≤ 1 ∧ (1 - t) * q0 + t * q1 = q ∧
      BobOpt v K l h p q0 s0 ∧ BobOpt v K l h p q1 s1 ∧
      EffAt v K l h q0 s0 ∧ EffAt v K l h q1 s1 ∧
      (1 - t) * (bob v K l h q0 s0 + sally v K l h q0 s0)
        + t * (bob v K l h q1 s1 + sally v K l h q1 s1) = welfare v K l h q p ∧
      (∀ s, BobOpt v K l h p q s →
        bob v K l h q s ≤ (1 - t) * bob v K l h q0 s0 + t * bob v K l h q1 s1) ∧
      ∀ (n : ℕ) (μ r : Fin n → ℝ) (s : Fin n → List (ℕ → ℝ)),
        (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 → (∀ i, 0 ≤ r i ∧ r i ≤ 1) → ∑ i, μ i * r i = q →
        (∀ i, BobOpt v K l h p (r i) (s i)) →
        ∑ i, μ i * sally v K l h (r i) (s i)
            ≤ (1 - t) * sally v K l h q0 s0 + t * sally v K l h q1 s1 ∧
        (∑ i, μ i * sally v K l h (r i) (s i)
            = (1 - t) * sally v K l h q0 s0 + t * sally v K l h q1 s1 →
          ∀ i, 0 < μ i → EffAt v K l h (r i) (s i)) := by
  obtain ⟨qs, E0, E1, qs0, qs1, o0, o1, e0, e1⟩ := core hv H hp
  -- the message `(t, q0, q1)` and a segmentation `E` optimal for Bob at `q`, `q0` and `q1`
  have msg : ∃ (t q0 q1 : ℝ) (s0 s1 E : List (ℕ → ℝ)),
      0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ q0 ∧ q0 ≤ 1 ∧ 0 ≤ q1 ∧ q1 ≤ 1 ∧ (1 - t) * q0 + t * q1 = q ∧
      BobOpt v K l h p q0 s0 ∧ BobOpt v K l h p q1 s1 ∧
      EffAt v K l h q0 s0 ∧ EffAt v K l h q1 s1 ∧ BobOpt v K l h p q E ∧
      BobOpt v K l h p q0 E ∧ BobOpt v K l h p q1 E := by
    rcases le_total q qs with c | c
    · refine ⟨q / qs, 0, qs, E0, E1, E0, div_nonneg q0' qs0.le, (div_le_one qs0).2 c,
        le_rfl, zero_le_one, qs0.le, qs1.le, ?_, o0 0 le_rfl qs0.le, o1 qs le_rfl qs1.le,
        e0, e1 qs qs0.le qs1.le, o0 q q0' c, o0 0 le_rfl qs0.le, o0 qs qs0.le le_rfl⟩
      rw [mul_zero, zero_add, div_mul_cancel₀ _ qs0.ne']
    · refine ⟨0, q, q, E1, E1, E1, le_rfl, zero_le_one, q0', q1', q0', q1', by ring,
        o1 q c q1', o1 q c q1', e1 q q0' q1', e1 q q0' q1', o1 q c q1', o1 q c q1', o1 q c q1'⟩
  obtain ⟨t, q0, q1, s0, s1, E, t0, t1, a0, a1, b0, b1, mean, O0, O1, F0, F1, OE, OE0, OE1⟩ := msg
  have same : ∀ {a : ℝ} {x y : List (ℕ → ℝ)}, BobOpt v K l h p a x → BobOpt v K l h p a y →
      bob v K l h a x = bob v K l h a y :=
    fun hx hy => le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)
  have lin : (1 - t) * bob v K l h q0 s0 + t * bob v K l h q1 s1 = bob v K l h q E := by
    rw [same O0 OE0, same O1 OE1, ← mean]; unfold bob; ring
  have welf : (1 - t) * welfare v K l h q0 p + t * welfare v K l h q1 p = welfare v K l h q p := by
    rw [← mean]; unfold welfare; ring
  have v0 := value_eq a0 a1 O0.1 F0
  have v1 := value_eq b0 b1 O1.1 F1
  have eff : (1 - t) * (bob v K l h q0 s0 + sally v K l h q0 s0)
      + t * (bob v K l h q1 s1 + sally v K l h q1 s1) = welfare v K l h q p := by
    rw [v0, v1, welf]
  refine ⟨t, q0, q1, s0, s1, t0, t1, a0, a1, b0, b1, mean, O0, O1, F0, F1, eff,
    fun s hs => by rw [lin]; exact le_of_eq (same hs OE), ?_⟩
  intro n μ r s μ0 μ1 r01 rq Os
  have target : (1 - t) * sally v K l h q0 s0 + t * sally v K l h q1 s1
      = welfare v K l h q p - bob v K l h q E := by
    rw [← lin, ← eff]; ring
  -- Jensen: Bob's value is convex in the belief
  have wsum : ∑ i, μ i * welfare v K l h (r i) p = welfare v K l h q p := by
    have : ∀ i, μ i * welfare v K l h (r i) p
        = μ i * Wv v K l p + (μ i * r i) * (Wv v K h p - Wv v K l p) := by
      intro i; unfold welfare; ring
    simp only [this, sum_add_distrib, ← Finset.sum_mul, μ1, rq]
    unfold welfare; ring
  have bsum : ∑ i, μ i * bob v K l h (r i) E = bob v K l h q E := by
    have : ∀ i, μ i * bob v K l h (r i) E
        = μ i * sB v K l E + (μ i * r i) * (sB v K h E - sB v K l E) := by
      intro i; unfold bob; ring
    simp only [this, sum_add_distrib, ← Finset.sum_mul, μ1, rq]
    unfold bob; ring
  have jensen : bob v K l h q E ≤ ∑ i, μ i * bob v K l h (r i) (s i) := by
    rw [← bsum]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((Os i).2 E OE.1) (μ0 i))
  have each : ∀ i, μ i * (bob v K l h (r i) (s i) + sally v K l h (r i) (s i))
      ≤ μ i * welfare v K l h (r i) p := fun i =>
    mul_le_mul_of_nonneg_left (value_le hv (r01 i).1 (r01 i).2 (Os i).1) (μ0 i)
  have total := sum_le_sum (s := univ) (fun i _ => each i)
  simp only [mul_add, sum_add_distrib] at total
  rw [wsum] at total
  refine ⟨by rw [target]; linarith, fun heq i hi => ?_⟩
  rw [target] at heq
  refine effAt_of_eq hv (r01 i).1 (r01 i).2 (Os i).1 ?_
  refine le_antisymm (value_le hv (r01 i).1 (r01 i).2 (Os i).1) (le_of_mul_le_mul_left ?_ hi)
  refine not_lt.1 (fun hlt => ?_)
  have := sum_lt_sum (s := univ) (fun i _ => each i) ⟨i, mem_univ i, hlt⟩
  simp only [mul_add, sum_add_distrib] at this
  rw [wsum] at this
  linarith

end

/-! ### Two rounds are needed: values 3, 6, 12, costs 0 and 4, uniform prior, `q = 1/3` -/

noncomputable def exV : ℕ → ℝ := fun n => if n = 0 then 3 else if n = 1 then 6 else 10 + n
noncomputable def exP : ℕ → ℝ := fun n => if n < 3 then 1/3 else 0

lemma exV_mono : StrictMono exV := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  match n with
  | 0 => norm_num [exV]
  | 1 => norm_num [exV]
  | n+2 => simp [exV]

lemma exCosts : Costs exV 1 0 4 :=
  ⟨by norm_num, by norm_num [exV], fun j hj => by
    have : j = 0 := by omega
    subst this; norm_num [exV]⟩

lemma exMkt : Mkt 1 exP :=
  ⟨fun i => by unfold exP; split_ifs <;> norm_num,
    fun i hi => if_neg (by omega)⟩

/-- Every best reply of Bob to Sally's silence leaves trade inefficient. -/
theorem one_round_not_enough {s : List (ℕ → ℝ)} (hs : BobOpt exV 1 0 4 exP (1/3) s) :
    ¬ EffAt exV 1 0 4 (1/3) s := by
  intro he
  have hv := exV_mono
  have H := exCosts
  have v0 : exV 0 = 3 := by norm_num [exV]
  have v1 : exV 1 = 6 := by norm_num [exV]
  have v2 : exV 2 = 12 := by norm_num [exV]
  have p0 : exP 0 = 1/3 := by norm_num [exP]
  have p1 : exP 1 = 1/3 := by norm_num [exP]
  have p2 : exP 2 = 1/3 := by norm_num [exP]
  have W : Wv exV 1 0 exP = 7 := by
    norm_num [Wv, sum_range_succ, v0, v1, v2, p0, p1, p2]
  have R : Rv exV 1 0 exP = 4 := by
    refine le_antisymm (Rv_le (fun i hi => ?_)) ?_
    · interval_cases i <;> norm_num [rev, tail, sum_Ico_eq_sum_range, sum_range_succ,
        v0, v1, v2, p0, p1, p2]
    · refine le_trans ?_ (rev_le_Rv 0 exP (i := 2) (by norm_num))
      norm_num [rev, tail, sum_Ico_eq_sum_range, v2, p2]
  have bl : (0:ℝ) < exV (1+1) := by norm_num [v2]
  obtain ⟨t, ht, htR, htz⟩ := bbm hv bl _ exP exMkt rfl
  have tB : sB exV 1 0 t = 3 := by
    have := sum_of_eff (v := exV) (K := 1) (c := 0) (s := t)
      (fun z hz => Eff_of_Low hv (ht.1 z hz).1 bl (htz z hz).1)
    have e : sR exV 1 0 t = 4 := by rw [sR, htR, R]
    rw [ht.2, W, e] at this; linarith
  have Bnn : ∀ (c : ℝ) (u : List (ℕ → ℝ)), Seg 1 exP u → ∀ z ∈ u, 0 ≤ Bv exV 1 c z := by
    intro c u hu z hz
    obtain ⟨i, hi⟩ := exists_opt exV 1 c z
    rw [mem_filter, mem_range] at hi
    refine le_trans (sum_nonneg (fun j hj => ?_)) (surplus_le_Bv hi.1 hi.2)
    exact mul_nonneg ((hu.1 z hz).1 j) (sub_nonneg.2 (hv.monotone (mem_Ico.1 hj).1))
  have sBnn : ∀ (c : ℝ) (u : List (ℕ → ℝ)), Seg 1 exP u → 0 ≤ sB exV 1 c u := by
    intro c u hu
    refine List.sum_nonneg (fun b hb => ?_)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
    exact Bnn c u hu z hz
  have low := hs.2 t ht
  have Gt := sBnn 4 t ht
  have G0 := sBnn 4 s hs.1
  have crit := critical hv H (m := 1/3) (p := exP)
    (fun G h1 _ => by simpa [v1, p1] using h1) hs.1
  simp only [show (1:ℕ)+1 = 2 from rfl, v1, v2, p2, W, R] at crit
  norm_num at crit
  have Rge : (4:ℝ) ≤ sR exV 1 0 s := by
    have := Rv_sum_le (v := exV) (K := 1) 0 s
    rwa [hs.1.2, R] at this
  have tot := sum_of_eff (v := exV) (K := 1) (c := 0) (s := s)
    (fun z hz => (he z hz).1 (by norm_num))
  rw [hs.1.2, W] at tot
  unfold bob at low
  have Fle : sB exV 1 0 s ≤ 3 := by linarith
  have G : sB exV 1 4 s = 0 := by linarith
  have Rs : sR exV 1 0 s ≤ 4 := by linarith
  have piece : ∀ z ∈ s, 6 * z 1 + 12 * z 2 ≤ Rv exV 1 0 z := by
    intro z hz
    have znn := (hs.1.1 z hz).1
    have B0 : Bv exV 1 4 z = 0 := by
      refine le_antisymm ?_ (Bnn 4 s hs.1 z hz)
      rw [← G]
      refine List.single_le_sum (fun b hb => ?_) _ (List.mem_map_of_mem hz)
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
      exact Bnn 4 s hs.1 w hw
    have eff : Rv exV 1 4 z = 2 * z 1 + 8 * z 2 := by
      have := (he z hz).2 (by norm_num)
      unfold Eff at this
      rw [B0, zero_add] at this
      rw [this]
      norm_num [Wv, sum_range_succ, v0, v1, v2]
      ring
    have r1 : rev exV 1 0 z 1 ≤ Rv exV 1 0 z := rev_le_Rv _ _ (by norm_num)
    have r2 : rev exV 1 0 z 2 ≤ Rv exV 1 0 z := rev_le_Rv _ _ (by norm_num)
    have t1 : tail 1 z 1 = z 1 + z 2 := tail_K z
    have t2 : tail 1 z 2 = z 2 := tail_top z
    rw [rev, t1, v1] at r1
    rw [rev, t2, v2] at r2
    obtain ⟨i, hi⟩ := exists_opt exV 1 4 z
    rw [mem_filter, mem_range] at hi
    have h0 : z 1 = 0 ∨ z 2 = 0 := by
      have hopt := hi.2
      rw [eff] at hopt
      have := znn 0; have := znn 1; have := znn 2
      have hi3 : i < 3 := hi.1
      interval_cases i
      · have t0 : tail 1 z 0 = z 0 + (z 1 + z 2) := by
          rw [tail_succ z (by norm_num), zero_add, t1]
        rw [rev, t0, v0] at hopt
        left; linarith
      · rw [rev, t1, v1] at hopt; right; linarith
      · rw [rev, t2, v2] at hopt; left; linarith
    rcases h0 with h0 | h0 <;> linarith
  have := List.sum_le_sum (l := s) (f := fun z => 6 * z 1 + 12 * z 2)
    (g := Rv exV 1 0) piece
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
    ← sum_apply_list, ← sum_apply_list, hs.1.2, p1, p2] at this
  unfold sR at Rs
  linarith

end ECC

#print axioms ECC.two_rounds_suffice
#print axioms ECC.one_round_not_enough
