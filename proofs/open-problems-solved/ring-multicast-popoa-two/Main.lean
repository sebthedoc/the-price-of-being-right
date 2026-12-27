import Mathlib

/-!
Conjecture 4.3 of arXiv 1507.04222 (= Conjecture 5.3 of Mamageishvili, Mihalák, Montemezzani,
Int. J. Game Theory 47 (2018), p. 1130):
"There are games that have POPoA arbitrarily close to 2."
(multicast network design game on a ring, fair cost sharing).

Ring: target `t` and players `0, …, n-1`, one per vertex.  Edges `0, …, n`.
Player `i` either goes left (edges `0..i`, `true`) or right (edges `i+1..n`, `false`).
-/

open Finset

namespace Ring

variable {n : ℕ}

/-- Player `i` with choice `b` uses edge `e`. -/
def uses (i : Fin n) (b : Bool) (e : Fin (n+1)) : Prop :=
  if b then e.val ≤ i.val else i.val < e.val

instance (i : Fin n) (b : Bool) (e : Fin (n+1)) : Decidable (uses i b e) := by
  unfold uses; infer_instance

/-- Number of players using edge `e`. -/
def load (s : Fin n → Bool) (e : Fin (n+1)) : ℕ :=
  (univ.filter fun i => uses i (s i) e).card

noncomputable def H (k : ℕ) : ℝ := ∑ j ∈ range k, 1 / ((j:ℝ) + 1)

/-- Rosenthal potential. -/
noncomputable def pot (c : Fin (n+1) → ℝ) (s : Fin n → Bool) : ℝ :=
  ∑ e, c e * H (load s e)

/-- Social cost: total cost of the edges that are used. -/
noncomputable def cost (c : Fin (n+1) → ℝ) (s : Fin n → Bool) : ℝ :=
  ∑ e, if load s e = 0 then 0 else c e

/-- The profile leaving edge `p` unused. -/
def skip (n p : ℕ) : Fin n → Bool := fun i => decide (i.val < p)

/-- `q.dist e` -/
def d (q e : ℕ) : ℕ := (q - e) + (e - q)

/-- Every profile loads edge `e` at least `|e - p|`, `p` = number of left-goers. -/
lemma load_ge (s : Fin n → Bool) (e : Fin (n+1)) :
    d (univ.filter fun i => s i = true).card e.val ≤ load s e := by
  set L := univ.filter fun i => s i = true with hL
  set B := univ.filter fun i : Fin n => i.val < e.val with hB
  set U := univ.filter fun i => uses i (s i) e with hU
  have hBc : B.card = e.val := by
    have he : e.val ≤ n := Nat.lt_succ_iff.mp e.isLt
    have : B.map Fin.valEmbedding = range e.val := by
      ext x
      simp only [hB, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
    simpa using congrArg Finset.card this
  have h1 : L ⊆ U ∪ B := by
    intro i hi
    have hi' : s i = true := by simpa [hL] using hi
    rw [mem_union]
    by_cases h : e.val ≤ i.val
    · left
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [uses, hi'] using h⟩
    · right; simp only [hB, mem_filter, mem_univ, true_and]; omega
  have h2 : B ⊆ U ∪ L := by
    intro i hi
    have hi' : i.val < e.val := by simpa [hB] using hi
    rw [mem_union]
    cases h : s i
    · left
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [uses, h] using hi'⟩
    · right; simpa [hL] using h
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 := (card_le_card h2).trans (card_union_le _ _)
  have : load s e = U.card := rfl
  unfold d
  omega

lemma load_skip (p : ℕ) (hp : p ≤ n) (e : Fin (n+1)) : load (skip n p) e = d p e.val := by
  have he : e.val ≤ n := Nat.lt_succ_iff.mp e.isLt
  have : (univ.filter fun i => uses i (skip n p i) e).map Fin.valEmbedding
      = Ico (min p e.val) (max p e.val) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico,
      uses, skip]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases h : a.val < p
      · simp [h] at ha; omega
      · simp [h] at ha; omega
    · intro hx
      have hxn : x < n := by omega
      refine ⟨⟨x, hxn⟩, ?_, rfl⟩
      by_cases h : x < p
      · simp [h]; omega
      · simp [h]; omega
  have := congrArg Finset.card this
  simp only [card_map, Nat.card_Ico] at this
  unfold load d
  omega

lemma H_succ (k : ℕ) : H (k+1) = H k + 1 / ((k:ℝ)+1) := by
  unfold H; rw [sum_range_succ]

lemma H_mono : Monotone H := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun j _ _ => by positivity)

lemma H_nonneg (k : ℕ) : 0 ≤ H k := sum_nonneg fun j _ => by positivity

lemma H_unbounded (C : ℝ) : ∃ k, C ≤ H k := by
  have := Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact (this.eventually_ge_atTop C).exists

/-- `H (a+k) - H a ≤ k/(a+1)`. -/
lemma H_diff (a k : ℕ) : H (a+k) ≤ H a + k / ((a:ℝ)+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, H_succ]
    have : (1:ℝ) / (((a+k:ℕ):ℝ)+1) ≤ 1 / ((a:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have e : ((k+1 : ℕ):ℝ) / ((a:ℝ)+1) = k / ((a:ℝ)+1) + 1 / ((a:ℝ)+1) := by
      push_cast; ring
    rw [e]; linarith

/-- Sum of `H |q-j|` over the block `j = 0..2m`. -/
noncomputable def S (m q : ℕ) : ℝ := ∑ j ∈ range (2*m+1), H (d q j)

lemma S_step (m q : ℕ) (hq : q ≤ 2*m) : S m (q+1) = S m q + H (q+1) - H (2*m - q) := by
  have h1 : S m (q+1) = (∑ j ∈ range (2*m), H (d q j)) + H (q+1) := by
    unfold S
    rw [sum_range_succ', show d (q+1) 0 = q+1 by unfold d; omega]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show d (q+1) (j+1) = d q j by unfold d; omega]
  have h2 : S m q = (∑ j ∈ range (2*m), H (d q j)) + H (2*m - q) := by
    unfold S
    rw [sum_range_succ]
    congr 2; unfold d; omega
  rw [h1, h2]; ring

/-- The block sum is minimised at the centre. -/
lemma S_left (m : ℕ) : ∀ k ≤ m, S m m ≤ S m (m - k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have h := S_step m (m-(k+1)) (by omega)
    have e : m - (k+1) + 1 = m - k := by omega
    rw [e] at h
    have : H (m-k) ≤ H (2*m - (m-(k+1))) := H_mono (by omega)
    linarith [ih (by omega)]

/-- Data of the construction. -/
noncomputable def A (n m : ℕ) : ℝ := (H (n - 2*m) - H m) / H (n - m)

noncomputable def c (n m : ℕ) : Fin (n+1) → ℝ := fun e =>
  if e.val ≤ 2*m then 1 / ((2*m+1 : ℕ):ℝ) else if e.val = n then A n m else 0

/-- potential of `skip n q` -/
noncomputable def g (n m q : ℕ) : ℝ := S m q / ((2*m+1 : ℕ):ℝ) + A n m * H (n - q)

lemma sum_c (n m : ℕ) (hn : 2*m < n) (f : ℕ → ℝ) :
    ∑ e : Fin (n+1), c n m e * f e.val
      = (∑ j ∈ range (2*m+1), f j) / ((2*m+1 : ℕ):ℝ) + A n m * f n := by
  have h : ∑ e : Fin (n+1), c n m e * f e.val
      = ∑ j ∈ range (n+1),
          ((if j ≤ 2*m then f j / ((2*m+1 : ℕ):ℝ) else 0) + (if j = n then A n m * f n else 0)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      (if j ≤ 2*m then f j / ((2*m+1 : ℕ):ℝ) else 0) + (if j = n then A n m * f n else 0))]
    refine sum_congr rfl fun e _ => ?_
    unfold c
    by_cases h1 : e.val ≤ 2*m
    · have h2 : e.val ≠ n := by omega
      simp [h1, h2]; ring
    · by_cases h2 : e.val = n
      · have : ¬ n ≤ 2*m := by omega
        simp [h2, this]
      · simp [h1, h2]
  rw [h, sum_add_distrib, sum_ite_eq' (range (n+1)) n, if_pos (by simp), sum_div,
    ← sum_filter]
  rw [show (range (n+1)).filter (fun j => j ≤ 2*m) = range (2*m+1) by
    ext x; simp; omega]

lemma pot_skip (n m q : ℕ) (hn : 2*m < n) (hq : q ≤ n) : pot (c n m) (skip n q) = g n m q := by
  unfold pot
  simp only [load_skip q hq]
  rw [sum_c n m hn (fun j => H (d q j))]
  unfold g S
  congr 2
  congr 1; unfold d; omega

section Min
variable (n m : ℕ) (hn : 2*m + (2*m+1)*(m+1) + m ≤ n)
include hn

lemma big : 3*m < n ∧ (2*m+1)*(m+1) ≤ n - 2*m := by
  have : 0 < (2*m+1)*(m+1) := by positivity
  omega

lemma A_nonneg : 0 ≤ A n m := by
  have := big n m hn
  exact div_nonneg (sub_nonneg.2 (H_mono (by omega))) (H_nonneg _)

lemma A_le_one : A n m ≤ 1 := by
  unfold A
  apply div_le_one_of_le₀ _ (H_nonneg _)
  have : H (n - 2*m) ≤ H (n - m) := H_mono (by omega)
  linarith [H_nonneg m]

/-- `g` increases on `[m, 2m]`. -/
lemma g_up (q : ℕ) (h1 : m ≤ q) (h2 : q < 2*m) : g n m q ≤ g n m (q+1) := by
  have hb := big n m hn
  have hS := S_step m q (by omega)
  have hH : H (n - q) = H (n - (q+1)) + 1 / (((n-(q+1) : ℕ):ℝ)+1) := by
    have : n - q = n - (q+1) + 1 := by omega
    rw [this, H_succ]
  have hd : (1:ℝ)/((m:ℝ)+1) ≤ H (q+1) - H (2*m - q) := by
    have a : H (m+1) ≤ H (q+1) := H_mono (by omega)
    have b : H (2*m - q) ≤ H m := H_mono (by omega)
    rw [H_succ] at a; linarith
  have hsmall : (1:ℝ) / (((n-(q+1) : ℕ):ℝ)+1)
      ≤ (1 / ((m:ℝ)+1)) / ((2*m+1 : ℕ):ℝ) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : (m+1)*(2*m+1) ≤ n-(q+1) + 1 := by
      rw [mul_comm]; omega
    exact_mod_cast this
  have hA : A n m * (1 / (((n-(q+1) : ℕ):ℝ)+1)) ≤ 1 / (((n-(q+1) : ℕ):ℝ)+1) :=
    mul_le_of_le_one_left (by positivity) (A_le_one n m hn)
  have key : (1 / ((m:ℝ)+1)) / ((2*m+1 : ℕ):ℝ) ≤ (H (q+1) - H (2*m - q)) / ((2*m+1 : ℕ):ℝ) :=
    div_le_div_of_nonneg_right hd (by positivity)
  have e : S m (q+1) / ((2*m+1 : ℕ):ℝ)
      = S m q / ((2*m+1 : ℕ):ℝ) + (H (q+1) - H (2*m - q)) / ((2*m+1 : ℕ):ℝ) := by
    rw [hS]; ring
  unfold g
  rw [e, hH, mul_add]
  linarith

/-- increments of `g` on `[2m, n)` -/
lemma g_step (q : ℕ) (h1 : 2*m ≤ q) (h2 : q < n) :
    g n m (q+1) - g n m q
      = (∑ j ∈ range (2*m+1), 1/(((q-j : ℕ):ℝ)+1)) / ((2*m+1 : ℕ):ℝ)
        - A n m * (1 / (((n-(q+1) : ℕ):ℝ)+1)) := by
  have hS : S m (q+1) = S m q + ∑ j ∈ range (2*m+1), 1/(((q-j : ℕ):ℝ)+1) := by
    unfold S
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ q := by simp at hj; omega
    have a : d (q+1) j = (q-j) + 1 := by unfold d; omega
    have b : d q j = q - j := by unfold d; omega
    rw [a, b, H_succ]
  have hH : H (n - q) = H (n - (q+1)) + 1 / (((n-(q+1) : ℕ):ℝ)+1) := by
    have : n - q = n - (q+1) + 1 := by omega
    rw [this, H_succ]
  unfold g
  rw [hS, hH]; ring

/-- the increments of `g` decrease: `g` is concave on `[2m, n]`. -/
lemma g_concave (q : ℕ) (h1 : 2*m ≤ q) (h2 : q+1 < n) :
    g n m (q+2) - g n m (q+1) ≤ g n m (q+1) - g n m q := by
  rw [g_step n m hn q h1 (by omega), g_step n m hn (q+1) (by omega) h2]
  apply sub_le_sub
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun j hj => one_div_le_one_div_of_le (by positivity) ?_
    have : q - j ≤ q+1 - j := by omega
    have : ((q-j : ℕ):ℝ) ≤ ((q+1-j : ℕ):ℝ) := by exact_mod_cast this
    linarith
  · apply mul_le_mul_of_nonneg_left _ (A_nonneg n m hn)
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : n-(q+1+1) ≤ n-(q+1) := by omega
    have : ((n-(q+1+1) : ℕ):ℝ) ≤ ((n-(q+1) : ℕ):ℝ) := by exact_mod_cast this
    linarith

lemma g_end : g n m m ≤ g n m n := by
  have hb := big n m hn
  have hN : (0:ℝ) < ((2*m+1 : ℕ):ℝ) := by positivity
  have h1 : S m m / ((2*m+1 : ℕ):ℝ) ≤ H m := by
    rw [div_le_iff₀ hN]
    have : S m m ≤ ∑ _j ∈ range (2*m+1), H m := by
      refine sum_le_sum fun j hj => H_mono ?_
      simp at hj; unfold d; omega
    simpa [mul_comm] using this
  have h2 : H (n - 2*m) ≤ S m n / ((2*m+1 : ℕ):ℝ) := by
    rw [le_div_iff₀ hN]
    have : ∑ _j ∈ range (2*m+1), H (n-2*m) ≤ S m n := by
      refine sum_le_sum fun j hj => H_mono ?_
      simp at hj; unfold d; omega
    simpa [mul_comm] using this
  have hpos : 0 < H (n - m) := by
    have : H 1 ≤ H (n-m) := H_mono (by omega)
    have : H 1 = 1 := by simp [H]
    linarith
  have hA : A n m * H (n - m) = H (n - 2*m) - H m := by
    unfold A; field_simp
  unfold g
  rw [hA, Nat.sub_self]
  simp only [H, range_zero, sum_empty, mul_zero, add_zero] at *
  linarith

/-- `skip n m` minimises the potential among the one-edge-skipping profiles. -/
lemma g_min (q : ℕ) (hq : q ≤ n) : g n m m ≤ g n m q := by
  have hb := big n m hn
  -- [m, 2m]
  have up : ∀ k, m + k ≤ 2*m → g n m m ≤ g n m (m+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (g_up n m hn (m+k) (by omega) (by omega))
  rcases lt_or_ge q m with h | h
  · have a := S_left m (m-q) (by omega)
    rw [show m - (m-q) = q by omega] at a
    have b : H (n-m) ≤ H (n-q) := H_mono (by omega)
    unfold g
    exact add_le_add (div_le_div_of_nonneg_right a (by positivity))
      (mul_le_mul_of_nonneg_left b (A_nonneg n m hn))
  rcases le_or_gt q (2*m) with h' | h'
  · have := up (q-m) (by omega)
    rwa [show m + (q-m) = q by omega] at this
  -- concave part
  have h2m : g n m m ≤ g n m (2*m) := by
    have := up m (by omega)
    rwa [show m + m = 2*m by omega] at this
  have hend := g_end n m hn
  by_contra hc
  push Not at hc
  have hdrop : g n m q < g n m (2*m) := lt_of_lt_of_le hc h2m
  -- some increment before `q` is negative
  have : ∃ r, 2*m ≤ r ∧ r < q ∧ g n m (r+1) - g n m r < 0 := by
    by_contra hne
    push Not at hne
    have mono : ∀ k, 2*m + k ≤ q → g n m (2*m) ≤ g n m (2*m+k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have := hne (2*m+k) (by omega) (by omega)
        have := ih (by omega)
        rw [← add_assoc]; linarith
    have := mono (q - 2*m) (by omega)
    rw [show 2*m + (q-2*m) = q by omega] at this
    linarith
  obtain ⟨r, hr1, hr2, hr3⟩ := this
  -- then all later increments are negative
  have neg : ∀ k, r + k < n → g n m (r+k+1) - g n m (r+k) < 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hr3
    | succ k ih =>
      intro hk
      have := g_concave n m hn (r+k) (by omega) (by omega)
      have := ih (by omega)
      rw [← add_assoc]; linarith
  have anti : ∀ k, q + k ≤ n → g n m (q+k) ≤ g n m q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have := neg (q+k-r) (by omega)
      rw [show r + (q+k-r) = q+k by omega] at this
      have := ih (by omega)
      rw [← add_assoc]; linarith
  have := anti (n-q) (by omega)
  rw [show q + (n-q) = n by omega] at this
  linarith

/-- `skip n m` minimises the potential among all `2^n` profiles. -/
lemma skip_min (s : Fin n → Bool) : pot (c n m) (skip n m) ≤ pot (c n m) s := by
  have hb := big n m hn
  set p := (univ.filter fun i => s i = true).card with hp
  have hpn : p ≤ n := by
    rw [hp]; exact (card_le_univ _).trans (by simp)
  have h1 : pot (c n m) (skip n p) ≤ pot (c n m) s := by
    unfold pot
    refine sum_le_sum fun e _ => ?_
    rw [load_skip p hpn]
    refine mul_le_mul_of_nonneg_left (H_mono (load_ge s e)) ?_
    unfold c; split_ifs
    · positivity
    · exact A_nonneg n m hn
    · exact le_rfl
  rw [pot_skip n m p (by omega) hpn] at h1
  rw [pot_skip n m m (by omega) (by omega)]
  exact (g_min n m hn p hpn).trans h1

end Min

lemma cost_skip (n m p : ℕ) (hn : 2*m < n) (hp : p ≤ n) :
    cost (c n m) (skip n p)
      = (∑ j ∈ range (2*m+1), if d p j = 0 then (0:ℝ) else 1) / ((2*m+1 : ℕ):ℝ)
        + A n m * (if d p n = 0 then 0 else 1) := by
  rw [← sum_c n m hn (fun j => if d p j = 0 then (0:ℝ) else 1)]
  unfold cost
  refine sum_congr rfl fun e _ => ?_
  rw [load_skip p hp]
  split_ifs <;> simp

lemma main_step (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1/2) :
    ∃ (n : ℕ) (c : Fin (n+1) → ℝ) (P Q : Fin n → Bool),
      (∀ e, 0 ≤ c e) ∧
      (∀ s, pot c P ≤ pot c s) ∧
      cost c Q = 1 ∧
      (∀ s, cost c Q ≤ cost c s) ∧
      (2 - ε) * cost c Q ≤ cost c P := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2/ε)
  obtain ⟨k, hk⟩ := H_unbounded (2*(H m + 1)/ε + 1)
  set n := k + 2*m + (2*m+1)*(m+1) + m with hndef
  have hn : 2*m + (2*m+1)*(m+1) + m ≤ n := by omega
  have hb := big n m hn
  have hN : (0:ℝ) < ((2*m+1 : ℕ):ℝ) := by positivity
  have hA0 := A_nonneg n m hn
  have hA1 := A_le_one n m hn
  -- size of the big edge
  have hbig : 2*(H m + 1)/ε + 1 ≤ H (n-m) := hk.trans (H_mono (by omega))
  have hpos : 0 < H (n-m) := by
    have : 0 ≤ 2*(H m + 1)/ε := div_nonneg (by linarith [H_nonneg m]) hε.le
    linarith
  have hclose : H (n-m) ≤ H (n - 2*m) + 1 := by
    have := H_diff (n-2*m) m
    rw [show n - 2*m + m = n - m by omega] at this
    have : (m:ℝ) / (((n-2*m : ℕ):ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : m ≤ n - 2*m + 1 := by omega
      exact_mod_cast this
    linarith
  have hA : 1 - ε/2 ≤ A n m := by
    unfold A
    rw [le_div_iff₀ hpos]
    have h2 : 2*(H m + 1) ≤ ε * H (n-m) := by
      have := mul_le_mul_of_nonneg_left hbig hε.le
      rw [mul_add, mul_div_cancel₀ _ hε.ne'] at this
      linarith
    nlinarith
  have hw : 1 / ((2*m+1 : ℕ):ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ hN]
    rw [div_lt_iff₀ hε] at hm
    push_cast
    nlinarith
  -- cost of P
  have hcP : cost (c n m) (skip n m) = 1 - 1 / ((2*m+1 : ℕ):ℝ) + A n m := by
    rw [cost_skip n m m (by omega) (by omega)]
    have hs : (∑ j ∈ range (2*m+1), if d m j = 0 then (0:ℝ) else 1) = ((2*m+1 : ℕ):ℝ) - 1 := by
      have : ∀ j, (if d m j = 0 then (0:ℝ) else 1) = 1 - (if j = m then 1 else 0) := by
        intro j
        have : d m j = 0 ↔ j = m := by unfold d; omega
        simp only [this]; split_ifs <;> simp
      simp only [this]
      rw [sum_sub_distrib, sum_ite_eq' (range (2*m+1)) m, if_pos (by simp; omega)]
      simp
    have hd : d m n ≠ 0 := by unfold d; omega
    rw [hs, if_neg hd, mul_one, sub_div, div_self hN.ne']
  have hcQ : cost (c n m) (skip n n) = 1 := by
    rw [cost_skip n m n (by omega) le_rfl]
    have hs : (∑ j ∈ range (2*m+1), if d n j = 0 then (0:ℝ) else 1) = ((2*m+1 : ℕ):ℝ) := by
      rw [sum_congr rfl (g := fun _ => (1:ℝ))]
      · simp
      · intro j hj
        simp at hj
        rw [if_neg]; unfold d; omega
    have hd : d n n = 0 := by unfold d; omega
    rw [hs, if_pos hd, mul_zero, add_zero, div_self hN.ne']
  have hc0 : ∀ e, 0 ≤ c n m e := by
    intro e; unfold c; split_ifs
    · positivity
    · exact hA0
    · exact le_rfl
  refine ⟨n, c n m, skip n m, skip n n, hc0, skip_min n m hn, hcQ, ?_, ?_⟩
  · intro s
    rw [hcQ]
    set p := (univ.filter fun i => s i = true).card with hp
    have hpn : p ≤ n := by
      rw [hp]; exact (card_le_univ _).trans (by simp)
    have hmax : ∀ e, c n m e ≤ A n m := by
      intro e; unfold c; split_ifs
      · linarith
      · exact le_rfl
      · exact hA0
    have htot : ∑ e, c n m e = 1 + A n m := by
      have := sum_c n m (by omega) (fun _ => (1:ℝ))
      simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at this
      rwa [div_self hN.ne'] at this
    have hpl : p < n+1 := by omega
    have hsplit := sum_erase_add univ (c n m) (mem_univ (⟨p, hpl⟩ : Fin (n+1)))
    have hle : ∑ e ∈ univ.erase (⟨p, hpl⟩ : Fin (n+1)), c n m e ≤ cost (c n m) s := by
      unfold cost
      refine (sum_le_sum fun e he => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun e _ _ => ?_)
      · have hne : e.val ≠ p := fun h => (mem_erase.1 he).1 (Fin.ext h)
        have hl := load_ge s e
        rw [← hp] at hl
        have : load s e ≠ 0 := by unfold d at hl; omega
        rw [if_neg this]
      · split_ifs
        · exact le_rfl
        · exact hc0 e
    linarith [hmax ⟨p, hpl⟩]
  · rw [hcQ, hcP]; linarith

/-- **Conjecture 4.3 (arXiv 1507.04222) / Conjecture 5.3 (IJGT 2018) is true:**
there are ring multicast games with potential-optimum price of anarchy arbitrarily close to 2.
For every `ε > 0` there is a ring game with non-negative edge costs, a profile `P` minimising
the potential over all profiles, and an optimal profile `Q` of cost `1`,
such that `cost P ≥ (2 - ε) * cost Q`. -/
theorem conjecture_true : ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (c : Fin (n+1) → ℝ) (P Q : Fin n → Bool),
      (∀ e, 0 ≤ c e) ∧
      (∀ s, pot c P ≤ pot c s) ∧
      cost c Q = 1 ∧
      (∀ s, cost c Q ≤ cost c s) ∧
      (2 - ε) * cost c Q ≤ cost c P := by
  intro ε hε
  obtain ⟨n, c, P, Q, h1, h2, h3, h4, h5⟩ :=
    main_step (min ε (1/2)) (lt_min hε (by norm_num)) (min_le_right _ _)
  refine ⟨n, c, P, Q, h1, h2, h3, h4, le_trans ?_ h5⟩
  rw [h3]; linarith [min_le_left ε (1/2)]

end Ring

#print axioms Ring.conjecture_true
