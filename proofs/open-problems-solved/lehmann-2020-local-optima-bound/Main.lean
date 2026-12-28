/-
Sharpness of the 1 + a² bound for local optima in a-submodular exchange economies.
Source of definitions: D. Lehmann, arXiv:1807.00304v4, Sections 4, 9, 11, 14.
-/
import Mathlib

open Finset

namespace LehmannSharp

section Defs
variable {X N : Type*} [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N]

/-- Section 4: free disposal and normalization. -/
structure IsValuation (v : Finset X → ℝ) : Prop where
  free : ∀ A B, A ⊆ B → v A ≤ v B
  empty : v ∅ = 0

/-- Definition 4: `v_W (A ∪ {x}) ≤ v_W A + a v_W {x}` for disjoint `W`, `A` and `x` outside both. -/
def ASubmodular (a : ℝ) (v : Finset X → ℝ) : Prop :=
  ∀ (W A : Finset X) (x : X), Disjoint W A → x ∉ W → x ∉ A →
    v (insert x A ∪ W) - v W ≤ (v (A ∪ W) - v W) + a * (v (insert x W) - v W)

/-- The bundle of agent `i` under the total allocation `f`. -/
def bundle (f : X → N) (i : N) : Finset X := univ.filter (fun j => f j = i)

/-- Social value of a total allocation. -/
def val (v : N → Finset X → ℝ) (f : X → N) : ℝ := ∑ i, v i (bundle f i)

/-- Definition 5: no transfer of a single item raises the sum of the two values. -/
def LocalOpt (v : N → Finset X → ℝ) (f : X → N) : Prop :=
  ∀ i k, i ≠ k → ∀ j ∈ bundle f i,
    v i ((bundle f i).erase j) + v k (insert j (bundle f k)) ≤
      v i (bundle f i) + v k (bundle f k)

/-- Section 4: fractional allocations. -/
structure Fractional (y : N → Finset X → ℝ) : Prop where
  nonneg : ∀ i D, 0 ≤ y i D
  agent : ∀ i, ∑ D, y i D ≤ 1
  item : ∀ j, ∑ i, ∑ D ∈ univ.filter (fun D => j ∈ D), y i D ≤ 1

def fval (v : N → Finset X → ℝ) (y : N → Finset X → ℝ) : ℝ := ∑ i, ∑ D, y i D * v i D

end Defs

/-! ## Upper bound, and it is never attained for `a > 1` -/

section Upper
variable {X N : Type*} [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N]
variable {a : ℝ} {v : N → Finset X → ℝ} {f : X → N}

/-- Price of item `j`: its marginal value for its holder. -/
def price (v : N → Finset X → ℝ) (f : X → N) (j : X) : ℝ :=
  v (f j) (bundle f (f j)) - v (f j) ((bundle f (f j)).erase j)

lemma gain_le {u : Finset X → ℝ} (hs : ASubmodular a u) (S T : Finset X) (h : Disjoint S T) :
    u (T ∪ S) - u S ≤ a * ∑ j ∈ T, (u (insert j S) - u S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [disjoint_insert_right] at h
    have h1 := hs S T x h.2 h.1 hx
    have h2 := ih h.2
    rw [sum_insert hx, mul_add]
    linarith

lemma marg_le {u : Finset X → ℝ} (h0 : u ∅ = 0) (hs : ASubmodular a u) (S T : Finset X)
    (h : T ⊆ S) : ∑ j ∈ T, (u S - u (S.erase j)) ≤ a * u T := by
  induction T using Finset.induction_on with
  | empty => simp [h0]
  | @insert x T hx ih =>
    rw [insert_subset_iff] at h
    have h2 := ih h.2
    have hsub : T ⊆ S.erase x := fun y hy =>
      mem_erase.2 ⟨fun e => hx (e ▸ hy), h.2 hy⟩
    have h1 := hs T (S.erase x \ T) x disjoint_sdiff hx (by simp)
    have e1 : insert x (S.erase x \ T) ∪ T = S := by
      rw [insert_union, sdiff_union_of_subset hsub, insert_erase h.1]
    have e2 : S.erase x \ T ∪ T = S.erase x := sdiff_union_of_subset hsub
    rw [e1, e2] at h1
    rw [sum_insert hx]
    linarith

lemma price_nonneg (hv : ∀ i, IsValuation (v i)) (j : X) : 0 ≤ price v f j :=
  sub_nonneg.2 ((hv _).free _ _ (erase_subset _ _))

lemma sum_price : ∑ j, price v f j
    = ∑ k, ∑ j ∈ bundle f k, (v k (bundle f k) - v k ((bundle f k).erase j)) := by
  rw [← sum_fiberwise univ f]
  refine sum_congr rfl (fun k _ => sum_congr rfl (fun j hj => ?_))
  have : f j = k := (mem_filter.1 hj).2
  simp only [price, this]

/-- `val y ≤ val f + a · (sum of prices)`. -/
lemma fval_le (ha : 1 ≤ a) (hv : ∀ i, IsValuation (v i)) (hs : ∀ i, ASubmodular a (v i))
    (hf : LocalOpt v f) {y : N → Finset X → ℝ} (hy : Fractional y) :
    fval v y ≤ val v f + a * ∑ j, price v f j := by
  have ha0 : 0 ≤ a := by linarith
  have key : ∀ i D, v i D ≤ v i (bundle f i) + a * ∑ j ∈ D, price v f j := by
    intro i D
    set S := bundle f i with hS
    have h1 : v i D ≤ v i ((D \ S) ∪ S) := (hv i).free _ _ (by
      rw [sdiff_union_self_eq_union]; exact subset_union_left)
    have h2 := gain_le (hs i) S (D \ S) disjoint_sdiff
    have h3 : ∑ j ∈ D \ S, (v i (insert j S) - v i S) ≤ ∑ j ∈ D, price v f j := by
      refine le_trans (sum_le_sum (fun j hj => ?_))
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => price_nonneg hv j))
      have hji : f j ≠ i := by
        have := (mem_sdiff.1 hj).2
        simpa [hS, bundle] using this
      have h := hf (f j) i hji j (by simp [bundle])
      rw [← hS] at h
      unfold price
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 ha0
    linarith
  have hb : ∀ i, 0 ≤ v i (bundle f i) := fun i => by
    have := (hv i).free ∅ (bundle f i) (empty_subset _)
    rwa [(hv i).empty] at this
  have step : ∀ i, ∑ D, y i D * v i D
      ≤ v i (bundle f i) + a * ∑ D, y i D * ∑ j ∈ D, price v f j := by
    intro i
    calc ∑ D, y i D * v i D
        ≤ ∑ D, (y i D * v i (bundle f i) + a * (y i D * ∑ j ∈ D, price v f j)) := by
          refine sum_le_sum (fun D _ => ?_)
          have := mul_le_mul_of_nonneg_left (key i D) (hy.nonneg i D)
          linarith
      _ = (∑ D, y i D) * v i (bundle f i) + a * ∑ D, y i D * ∑ j ∈ D, price v f j := by
          rw [sum_add_distrib, sum_mul, mul_sum]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right (hy.agent i) (hb i)
          linarith
  have swap : ∀ i, ∑ D, y i D * ∑ j ∈ D, price v f j
      = ∑ j, price v f j * ∑ D ∈ univ.filter (fun D => j ∈ D), y i D := by
    intro i
    simp_rw [mul_sum, sum_filter]
    rw [sum_comm' (s' := fun j => univ.filter (fun D => j ∈ D)) (t' := univ) (by simp)]
    refine sum_congr rfl (fun j _ => ?_)
    rw [sum_filter]
    refine sum_congr rfl (fun D _ => ?_)
    split_ifs <;> ring
  have last : ∑ i, ∑ D, y i D * ∑ j ∈ D, price v f j ≤ ∑ j, price v f j := by
    simp_rw [swap]
    rw [sum_comm]
    refine sum_le_sum (fun j _ => ?_)
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left (hy.item j) (price_nonneg (f := f) hv j)
    linarith
  calc fval v y
      ≤ ∑ i, (v i (bundle f i) + a * ∑ D, y i D * ∑ j ∈ D, price v f j) :=
        sum_le_sum (fun i _ => step i)
    _ = val v f + a * ∑ i, ∑ D, y i D * ∑ j ∈ D, price v f j := by
        rw [sum_add_distrib, mul_sum]; rfl
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left last ha0
        linarith

lemma sum_price_le (hv : ∀ i, IsValuation (v i)) (hs : ∀ i, ASubmodular a (v i)) :
    ∑ j, price v f j ≤ a * val v f := by
  rw [sum_price, val, mul_sum]
  exact sum_le_sum (fun k _ => marg_le (hv k).empty (hs k) _ _ Subset.rfl)

/-- With a positive price somewhere and `a > 1` the inequality is strict. -/
lemma sum_price_lt (ha : 1 < a) (hv : ∀ i, IsValuation (v i)) (hs : ∀ i, ASubmodular a (v i))
    {j₀ : X} (h0 : 0 < price v f j₀) : ∑ j, price v f j < a * val v f := by
  rw [sum_price, val, mul_sum]
  refine sum_lt_sum (fun k _ => marg_le (hv k).empty (hs k) _ _ Subset.rfl)
    ⟨f j₀, mem_univ _, ?_⟩
  set S := bundle f (f j₀) with hS
  have hj : j₀ ∈ S := by simp [hS, bundle]
  have h1 := marg_le (hv (f j₀)).empty (hs (f j₀)) S (S.erase j₀) (erase_subset _ _)
  have h2 := add_sum_erase S (fun j => v (f j₀) S - v (f j₀) (S.erase j)) hj
  have h3 : price v f j₀ = v (f j₀) S - v (f j₀) (S.erase j₀) := rfl
  have h4 : 0 < (a - 1) * price v f j₀ := mul_pos (by linarith) h0
  have h5 : a * v (f j₀) (S.erase j₀) = a * v (f j₀) S - a * price v f j₀ := by
    rw [h3]; ring
  linarith

/-- Theorem 3 of the paper. -/
theorem upper_bound (ha : 1 ≤ a) (hv : ∀ i, IsValuation (v i)) (hs : ∀ i, ASubmodular a (v i))
    (hf : LocalOpt v f) {y : N → Finset X → ℝ} (hy : Fractional y) :
    fval v y ≤ (1 + a ^ 2) * val v f := by
  have h1 := fval_le ha hv hs hf hy
  have h2 := mul_le_mul_of_nonneg_left (sum_price_le (f := f) hv hs) (show (0:ℝ) ≤ a by linarith)
  nlinarith

/-- For `a > 1` no finite economy with `val f > 0` attains `1 + a²`. -/
theorem never_attained (ha : 1 < a) (hv : ∀ i, IsValuation (v i))
    (hs : ∀ i, ASubmodular a (v i)) (hf : LocalOpt v f) (hpos : 0 < val v f)
    {y : N → Finset X → ℝ} (hy : Fractional y) :
    fval v y < (1 + a ^ 2) * val v f := by
  have h1 := fval_le ha.le hv hs hf hy
  have ha0 : 0 < a := by linarith
  have h3 : ∑ j, price v f j < a * val v f := by
    by_cases h : ∃ j, 0 < price v f j
    · obtain ⟨j, hj⟩ := h
      exact sum_price_lt ha hv hs hj
    · push Not at h
      exact lt_of_le_of_lt (sum_nonpos (fun j _ => h j)) (mul_pos ha0 hpos)
  have h2 := mul_lt_mul_of_pos_left h3 ha0
  nlinarith

end Upper

/-! ## The family: two agents, items `some t` (`t < m`) and one extra item `none` -/

section Family
variable (a : ℝ) (m : ℕ)

/-- Value of `c` ordinary items for agent 0: additive, except that the last one is worth `a`. -/
def w (c : ℕ) : ℝ := if c = m then (m:ℝ) - 1 + a else c

/-- Value of `c` ordinary items for agent 1. -/
def g (c : ℕ) : ℝ := if c = 0 then 0 else a + a ^ 2 * ((c:ℝ) - 1)

def u0 (T : Finset (Option (Fin m))) : ℝ := if none ∈ T then (m:ℝ) - 1 + a else w a m T.card
def u1 (T : Finset (Option (Fin m))) : ℝ := g a (T.erase none).card

def u : Fin 2 → Finset (Option (Fin m)) → ℝ := ![u0 a m, u1 a m]

/-- The local optimum: agent 0 holds the `m` ordinary items, agent 1 holds `none`. -/
def fLoc : Option (Fin m) → Fin 2 := fun j => if j = none then 1 else 0
/-- The better allocation: the two are swapped. -/
def fOpt : Option (Fin m) → Fin 2 := fun j => if j = none then 0 else 1

variable {a m}

lemma w_step (ha : 1 ≤ a) {c : ℕ} (hc : c + 1 ≤ m) :
    1 ≤ w a m (c+1) - w a m c ∧ w a m (c+1) - w a m c ≤ a := by
  have hcm : c ≠ m := by omega
  unfold w
  rw [if_neg hcm]
  split_ifs with h
  · have : (m:ℝ) = c + 1 := by exact_mod_cast h.symm
    constructor <;> linarith
  · push_cast
    constructor <;> linarith

lemma w_mono (ha : 1 ≤ a) {c d : ℕ} (h : c ≤ d) (hd : d ≤ m) : w a m c ≤ w a m d := by
  induction d, h using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih =>
    have := (w_step ha hd).1
    have := ih (by omega)
    linarith

lemma g_step (ha : 1 ≤ a) (c : ℕ) :
    a ≤ g a (c+1) - g a c ∧ g a (c+1) - g a c ≤ a ^ 2 := by
  have h2 : a ≤ a ^ 2 := by nlinarith
  unfold g
  rcases c with _ | c
  · simp [h2]
  · rw [if_neg (by omega), if_neg (by omega)]
    push_cast
    constructor <;> nlinarith

lemma g_mono (ha : 1 ≤ a) : Monotone (g a) :=
  monotone_nat_of_le_succ (fun c => by have := (g_step ha c).1; linarith)

lemma card_le (T : Finset (Option (Fin m))) (h : none ∉ T) : T.card ≤ m := by
  have h1 : T ⊆ univ.erase none := fun x hx =>
    mem_erase.2 ⟨fun e => h (e ▸ hx), mem_univ _⟩
  simpa using card_le_card h1

lemma w_le (ha : 1 ≤ a) {c : ℕ} (hc : c ≤ m) : w a m c ≤ (m:ℝ) - 1 + a := by
  have : w a m m = (m:ℝ) - 1 + a := if_pos rfl
  exact this ▸ w_mono ha hc le_rfl

lemma val_u0 (ha : 1 ≤ a) (hm : 1 ≤ m) : IsValuation (u0 a m) where
  free A B h := by
    unfold u0
    by_cases hA : none ∈ A
    · rw [if_pos hA, if_pos (h hA)]
    rw [if_neg hA]
    split_ifs with hB
    · exact w_le ha (card_le A hA)
    · exact w_mono ha (card_le_card h) (card_le B hB)
  empty := by
    simp [u0, w, show ¬ (0 = m) by omega]

lemma val_u1 (ha : 1 ≤ a) : IsValuation (u1 a m) where
  free A B h := g_mono ha (card_le_card (erase_subset_erase _ h))
  empty := by simp [u1, g]

lemma sub_u0 (ha : 1 ≤ a) : ASubmodular a (u0 a m) := by
  intro W A x hd hxW hxA
  have ha0 : 0 ≤ a := by linarith
  by_cases hW : none ∈ W
  · simp [u0, hW]
  have eW : u0 a m W = w a m W.card := if_neg hW
  have hWm := card_le W hW
  by_cases hx : x = none
  · subst hx
    have hA : (none : Option (Fin m)) ∉ A := hxA
    have hAW : none ∉ A ∪ W := by simp [hA, hW]
    have e1 : u0 a m (insert none A ∪ W) = (m:ℝ) - 1 + a := if_pos (by simp)
    have e2 : u0 a m (insert none W) = (m:ℝ) - 1 + a := if_pos (by simp)
    have e3 : u0 a m (A ∪ W) = w a m (A ∪ W).card := if_neg hAW
    rw [e1, e2, e3, eW]
    have h1 := w_mono ha (card_le_card (subset_union_right : W ⊆ A ∪ W)) (card_le _ hAW)
    have h2 := w_le ha hWm
    have h3 := mul_le_mul_of_nonneg_right ha
      (show 0 ≤ (m:ℝ) - 1 + a - w a m W.card by linarith)
    linarith
  have hxWn : none ∉ insert x W := by
    simp only [mem_insert, not_or]; exact ⟨Ne.symm hx, hW⟩
  have e2 : u0 a m (insert x W) = w a m (W.card + 1) := by
    rw [u0, if_neg hxWn, card_insert_of_notMem hxW]
  have hW1 : W.card + 1 ≤ m := by
    have := card_le _ hxWn
    rwa [card_insert_of_notMem hxW] at this
  have s1 := (w_step ha hW1).1
  have h3 := mul_le_mul_of_nonneg_left s1 ha0
  by_cases hA : none ∈ A
  · have e1 : u0 a m (insert x A ∪ W) = (m:ℝ) - 1 + a := if_pos (by simp [hA])
    have e3 : u0 a m (A ∪ W) = (m:ℝ) - 1 + a := if_pos (by simp [hA])
    rw [e1, e2, e3, eW]
    linarith
  have hAW : none ∉ A ∪ W := by simp [hA, hW]
  have hxAW : x ∉ A ∪ W := by simp [hxA, hxW]
  have hbig : none ∉ insert x (A ∪ W) := by
    simp only [mem_insert, not_or]; exact ⟨Ne.symm hx, hAW⟩
  have e1 : u0 a m (insert x A ∪ W) = w a m ((A ∪ W).card + 1) := by
    rw [insert_union, u0, if_neg hbig, card_insert_of_notMem hxAW]
  have e3 : u0 a m (A ∪ W) = w a m (A ∪ W).card := if_neg hAW
  have hAW1 : (A ∪ W).card + 1 ≤ m := by
    have := card_le _ hbig
    rwa [card_insert_of_notMem hxAW] at this
  have s2 := (w_step ha hAW1).2
  rw [e1, e2, e3, eW]
  linarith

lemma sub_u1 (ha : 1 ≤ a) : ASubmodular a (u1 a m) := by
  intro W A x hd hxW hxA
  have ha0 : 0 ≤ a := by linarith
  unfold u1
  by_cases hx : x = none
  · subst hx
    have e1 : (insert none A ∪ W).erase none = (A ∪ W).erase none := by
      rw [insert_union, erase_insert_eq_erase]
    rw [e1, erase_insert_eq_erase]
    simp
  have hxAW : x ∉ (A ∪ W).erase none := by simp [hxA, hxW]
  have hxW' : x ∉ W.erase none := by simp [hxW]
  rw [insert_union, erase_insert_of_ne hx, erase_insert_of_ne hx,
    card_insert_of_notMem hxAW, card_insert_of_notMem hxW']
  have s1 := (g_step ha ((A ∪ W).erase none).card).2
  have s2 := mul_le_mul_of_nonneg_left (g_step ha (W.erase none).card).1 ha0
  nlinarith

lemma b0 : bundle (fLoc m) 0 = univ.erase none := by
  ext j; cases j <;> simp [bundle, fLoc]
lemma b1 : bundle (fLoc m) 1 = {none} := by
  ext j; cases j <;> simp [bundle, fLoc]
lemma c0 : bundle (fOpt m) 0 = {none} := by
  ext j; cases j <;> simp [bundle, fOpt]
lemma c1 : bundle (fOpt m) 1 = univ.erase none := by
  ext j; cases j <;> simp [bundle, fOpt]

lemma card_items : (univ.erase (none : Option (Fin m))).card = m := by simp

lemma u0_items : u0 a m (univ.erase none) = (m:ℝ) - 1 + a := by
  rw [u0, if_neg (notMem_erase _ _), card_items, w, if_pos rfl]

lemma u1_none : u1 a m {none} = 0 := by simp [u1, g]

lemma val_loc : val (u a m) (fLoc m) = (m:ℝ) - 1 + a := by
  simp [val, Fin.sum_univ_two, u, b0, b1, u0_items, u1_none]

lemma val_opt (hm : 1 ≤ m) :
    val (u a m) (fOpt m) = ((m:ℝ) - 1 + a) + (a + a ^ 2 * ((m:ℝ) - 1)) := by
  have h1 : u1 a m (univ.erase none) = a + a ^ 2 * ((m:ℝ) - 1) := by
    rw [u1, erase_idem, card_items, g, if_neg (by omega)]
  have h0 : u0 a m {none} = (m:ℝ) - 1 + a := if_pos (mem_singleton_self _)
  simp [val, Fin.sum_univ_two, u, c0, c1, h0, h1]

lemma loc_opt (hm : 1 ≤ m) : LocalOpt (u a m) (fLoc m) := by
  intro i k hik j hj
  fin_cases i <;> fin_cases k <;> simp at hik
  · simp only [Fin.zero_eta, Fin.mk_one, b0, b1, u, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hj ⊢
    have hj' : j ≠ none := (mem_erase.1 hj).1
    have h1 : u0 a m ((univ.erase none).erase j) = (m:ℝ) - 1 := by
      rw [u0, if_neg (by simp), card_erase_of_mem hj, card_items, w, if_neg (by omega),
        Nat.cast_sub hm, Nat.cast_one]
    have h2 : u1 a m (insert j {none}) = a := by
      have : (insert j ({none} : Finset (Option (Fin m)))).erase none = {j} := by
        rw [erase_insert_of_ne hj']; simp
      rw [u1, this]; simp [g]
    rw [h1, h2, u0_items, u1_none]
    linarith
  · simp only [Fin.zero_eta, Fin.mk_one, b0, b1, u, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hj ⊢
    obtain rfl := mem_singleton.1 hj
    have h1 : u1 a m (({none} : Finset (Option (Fin m))).erase none) = 0 := by simp [u1, g]
    have h2 : u0 a m (insert none (univ.erase none)) = (m:ℝ) - 1 + a := if_pos (by simp)
    rw [h1, h2, u0_items, u1_none]

lemma vals (ha : 1 ≤ a) (hm : 1 ≤ m) : ∀ i, IsValuation (u a m i) := by
  intro i; fin_cases i
  · exact val_u0 ha hm
  · exact val_u1 ha

lemma subs (ha : 1 ≤ a) : ∀ i, ASubmodular a (u a m i) := by
  intro i; fin_cases i
  · exact sub_u0 ha
  · exact sub_u1 ha

end Family

/-- **Sharpness.** For every `a ≥ 1` and every `c < 1 + a²` there is an a-submodular exchange
economy with two agents and a local optimum `f` such that some allocation `h` (integral) is worth
more than `c` times `val f`. Hence the constant `1 + a²` cannot be lowered. -/
theorem sharp (a : ℝ) (ha : 1 ≤ a) (c : ℝ) (hc : c < 1 + a ^ 2) :
    ∃ (m : ℕ) (v : Fin 2 → Finset (Option (Fin m)) → ℝ) (f h : Option (Fin m) → Fin 2),
      (∀ i, IsValuation (v i)) ∧ (∀ i, ASubmodular a (v i)) ∧ LocalOpt v f ∧
      0 < val v f ∧ c * val v f < val v h := by
  have hd : 0 < 1 + a ^ 2 - c := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((a ^ 3 - a) / (1 + a ^ 2 - c))
  have hm : 1 ≤ n + 1 := by omega
  refine ⟨n+1, u a (n+1), fLoc (n+1), fOpt (n+1), vals ha hm, subs ha, loc_opt hm, ?_, ?_⟩
  · rw [val_loc]
    have : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    push_cast; linarith
  · rw [val_loc, val_opt hm]
    push_cast
    rw [div_lt_iff₀ hd] at hn
    have h1 : 0 ≤ a * (1 + a ^ 2 - c) := mul_nonneg (by linarith) hd.le
    nlinarith

end LehmannSharp

#print axioms LehmannSharp.sharp
#print axioms LehmannSharp.upper_bound
#print axioms LehmannSharp.never_attained
