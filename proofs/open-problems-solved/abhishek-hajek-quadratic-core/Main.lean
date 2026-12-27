import Mathlib

/-!
V. Abhishek and B. Hajek, "On the Incentive to Deviate in Core Selecting Combinatorial Auctions",
arXiv 1209.2131, conjecture: under the quadratic payment rule with Vickrey reference prices, the
price paid by a winning buyer increases no faster than the bid.  It is false, and the ratio is
unbounded.
-/

open Finset

namespace QuadraticCore

/-! ## The model of Section II -/

variable {B M : Type*} [Fintype B] [DecidableEq B] [DecidableEq M]

/-- A coalition is feasible if the bundles of its members are mutually disjoint. -/
def Feasible (S : B → Finset M) (T : Finset B) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j)

instance (S : B → Finset M) : DecidablePred (Feasible S) := fun T => by
  unfold Feasible; infer_instance

/-- `W` solves the winner determination problem (1). -/
def Efficient (S : B → Finset M) (b : B → ℝ) (W : Finset B) : Prop :=
  Feasible S W ∧ ∀ T, Feasible S T → ∑ i ∈ T, b i ≤ ∑ i ∈ W, b i

lemma empty_mem (S : B → Finset M) (j : B) :
    (∅ : Finset B) ∈ univ.filter fun T => Feasible S T ∧ j ∉ T :=
  mem_filter.2 ⟨mem_univ _, by simp [Feasible], by simp⟩

/-- The Vickrey price (2). -/
noncomputable def vickrey (S : B → Finset M) (b : B → ℝ) (W : Finset B) (j : B) : ℝ :=
  (univ.filter fun T => Feasible S T ∧ j ∉ T).sup' ⟨∅, empty_mem S j⟩ (fun T => ∑ i ∈ T, b i) -
    ∑ i ∈ W.erase j, b i

/-- The core: no blocking coalition, and individual rationality. -/
def Core (S : B → Finset M) (b : B → ℝ) (W : Finset B) (p : B → ℝ) : Prop :=
  (∀ C, Feasible S C → ∑ i ∈ C \ W, b i ≤ ∑ i ∈ W \ C, p i) ∧ ∀ i ∈ W, p i ≤ b i

/-- Squared distance from the Vickrey vector. -/
noncomputable def dist2 (S : B → Finset M) (b : B → ℝ) (W : Finset B) (p : B → ℝ) : ℝ :=
  ∑ i ∈ W, (p i - vickrey S b W i) ^ 2

/-- `p` is the price vector of the quadratic rule: the core point closest to the Vickrey vector. -/
def QuadraticPrice (S : B → Finset M) (b : B → ℝ) (W : Finset B) (p : B → ℝ) : Prop :=
  Core S b W p ∧ ∀ q, Core S b W q → dist2 S b W p ≤ dist2 S b W q

/-! ## The auction

`k * k + 1` items. Buyer `0` and buyers `(r, c)` each bid for one item of their own and win. For
each `(r, c)` a losing buyer bids `1` for the pair of items of `0` and `(r, c)`; for each row `r`
a losing buyer bids `(k + 2) / 2` for the item of `0` together with the items of the row. -/

variable (k : ℕ)

abbrev Item := Option (Fin k × Fin k)
abbrev Buyer := Item k ⊕ ((Fin k × Fin k) ⊕ Fin k)

def row (r : Fin k) : Finset (Item k) := univ.image fun c => some (r, c)

def bundle : Buyer k → Finset (Item k)
  | .inl i => {i}
  | .inr (.inl x) => {none, some x}
  | .inr (.inr r) => insert none (row k r)

/-- The winners. -/
def W : Finset (Buyer k) := univ.image Sum.inl

noncomputable def big : ℝ := (k + 2) / 2

/-- All bids; `s` is the bid of buyer `0`, everything else is held fixed. -/
noncomputable def bid (s : ℝ) : Buyer k → ℝ
  | .inl none => s
  | .inl (some _) => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => big k

/-- Items covered by a losing bid. -/
def need (l : (Fin k × Fin k) ⊕ Fin k) : Finset (Item k) := bundle k (.inr l)

lemma none_mem_need (l) : none ∈ need k l := by
  cases l <;> simp [need, bundle]

lemma sum_W (f : Buyer k → ℝ) : ∑ i ∈ W k, f i = ∑ i : Item k, f (.inl i) := by
  unfold W; rw [sum_image Sum.inl_injective.injOn]

lemma sum_items (f : Item k → ℝ) : ∑ i, f i = f none + ∑ x, f (some x) := Fintype.sum_option f

lemma card_row (r : Fin k) : (row k r).card = k := by
  unfold row
  rw [card_image_of_injective _ fun a b h => by simpa using h]
  simp

/-- Value of a coalition that contains the losing buyer `l`: at best `l` plus every winner whose
item `l` does not use. -/
def top (l : (Fin k × Fin k) ⊕ Fin k) (A : Finset (Item k)) : Finset (Buyer k) :=
  insert (.inr l) ((univ \ A).image Sum.inl)

lemma top_feasible (l) (A : Finset (Item k)) (h : need k l ⊆ A) :
    Feasible (bundle k) (top k l A) := by
  have key : ∀ i, i ∉ A → Disjoint (bundle k (.inl i)) (bundle k (.inr l)) := by
    intro i hi
    simp only [bundle.eq_1, disjoint_singleton_left]
    exact fun hc => hi (h hc)
  intro a ha c hc hac
  simp only [top, mem_insert, mem_image, mem_sdiff, mem_univ, true_and] at ha hc
  rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hc with rfl | ⟨j, hj, rfl⟩
  · exact absurd rfl hac
  · exact (key j hj).symm
  · exact key i hi
  · simp only [bundle, disjoint_singleton_left, mem_singleton]
    exact fun e => hac (by rw [e])

lemma sum_top (s : ℝ) (l) (A : Finset (Item k)) :
    ∑ i ∈ top k l A, bid k s i = bid k s (.inr l) + ∑ i ∈ univ \ A, bid k s (.inl i) := by
  unfold top
  rw [sum_insert (by simp), sum_image (by simp)]

/-- Every feasible coalition is either winners only, or one loser plus winners it leaves free. -/
lemma feasible_cases (T : Finset (Buyer k)) (hT : Feasible (bundle k) T) :
    T ⊆ W k ∨ ∃ l, .inr l ∈ T ∧ ∀ x ∈ T, x = .inr l ∨ ∃ i, i ∉ need k l ∧ x = .inl i := by
  by_cases h : ∃ l, (.inr l : Buyer k) ∈ T
  · obtain ⟨l, hl⟩ := h
    refine Or.inr ⟨l, hl, fun x hx => ?_⟩
    by_cases e : x = .inr l
    · exact Or.inl e
    have d := hT x hx _ hl e
    rcases x with i | l'
    · refine Or.inr ⟨i, fun hc => ?_, rfl⟩
      exact disjoint_left.1 d (by simp [bundle]) hc
    · exact absurd (none_mem_need k l) (disjoint_left.1 d (none_mem_need k l'))
  · refine Or.inl fun x hx => ?_
    rcases x with i | l
    · simp [W]
    · exact absurd ⟨l, hx⟩ h

variable {k}

lemma bid_nonneg {s : ℝ} (hs : 0 ≤ s) (x : Buyer k) : 0 ≤ bid k s x := by
  unfold bid big
  split <;> first | exact hs | positivity

lemma total (s : ℝ) : ∑ i : Item k, bid k s (.inl i) = s + k * k := by
  rw [sum_items]; simp [bid]

/-- Value of the winners outside the bundle of a loser. -/
lemma rest (s : ℝ) (A : Finset (Item k)) (h : none ∈ A) :
    ∑ i ∈ univ \ A, bid k s (.inl i) = k * k + 1 - A.card := by
  have : ∀ i ∈ univ \ A, bid k s (.inl i) = 1 := by
    intro i hi
    rcases i with _ | x
    · exact absurd h (mem_sdiff.1 hi).2
    · rfl
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, card_univ_diff,
    Nat.cast_sub (card_le_univ A)]
  simp

lemma card_need_pair (x : Fin k × Fin k) : (need k (.inl x)).card = 2 := by
  simp [need, bundle]

lemma card_need_row (r : Fin k) : (need k (.inr r)).card = k + 1 := by
  simp only [need, bundle]
  rw [card_insert_of_notMem (by simp [row]), card_row]

/-- Bound on a feasible coalition through its loser: used for efficiency and Vickrey prices. -/
lemma sum_le_of_loser {s : ℝ} (hs : 0 ≤ s) (T : Finset (Buyer k)) (l)
    (hl : (.inr l : Buyer k) ∈ T)
    (hT : ∀ x ∈ T, x = .inr l ∨ ∃ i, i ∉ need k l ∧ x = .inl i)
    (A : Finset (Item k)) (hA : need k l ⊆ A)
    (hTA : ∀ i, (.inl i : Buyer k) ∈ T → i ∉ A) :
    ∑ i ∈ T, bid k s i ≤ bid k s (.inr l) + ∑ i ∈ univ \ A, bid k s (.inl i) := by
  rw [← sum_top]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => bid_nonneg hs x
  unfold top
  rcases hT x hx with rfl | ⟨i, _, rfl⟩
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hTA i hx⟩))

lemma big_le (hk : 3 ≤ k) : big k ≤ k := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold big; linarith

/-- The winners are efficient for every bid `s ∈ [0, 1]` of buyer `0`. -/
lemma efficient (hk : 3 ≤ k) {s : ℝ} (s0 : 0 ≤ s) : Efficient (bundle k) (bid k s) (W k) := by
  refine ⟨?_, fun T hT => ?_⟩
  · intro a ha c hc hac
    simp only [W, mem_image, mem_univ, true_and] at ha hc
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hc
    simp only [bundle, disjoint_singleton_left, mem_singleton]
    exact fun e => hac (by rw [e])
  rcases feasible_cases k T hT with h | ⟨l, hl, h⟩
  · exact sum_le_sum_of_subset_of_nonneg h fun x _ _ => bid_nonneg s0 x
  have hTA : ∀ i, (.inl i : Buyer k) ∈ T → i ∉ need k l := by
    intro i hi
    rcases h _ hi with e | ⟨j, hj, e⟩
    · cases e
    · cases e; exact hj
  refine (sum_le_of_loser s0 T l hl h _ subset_rfl hTA).trans ?_
  rw [rest s _ (none_mem_need k l), sum_W, total]
  rcases l with x | r
  · rw [card_need_pair]; simp only [bid]; push_cast; linarith
  · rw [card_need_row]; simp only [bid]; push_cast; linarith [big_le hk]

lemma vickrey_zero (hk : 3 ≤ k) {s : ℝ} (s0 : 0 ≤ s) :
    vickrey (bundle k) (bid k s) (W k) (.inl none) = 0 := by
  have others : ∑ i ∈ (W k).erase (.inl none), bid k s i = k * k := by
    rw [sum_erase_eq_sub (by simp [W]), sum_W, total]; simp [bid]
  unfold vickrey
  rw [others, sub_eq_zero]
  apply le_antisymm
  · refine sup'_le _ _ fun T hT => ?_
    rw [mem_filter] at hT
    obtain ⟨-, hT, h0⟩ := hT
    rcases feasible_cases k T hT with h | ⟨l, hl, h⟩
    · rw [← others]
      exact sum_le_sum_of_subset_of_nonneg
        (fun x hx => mem_erase.2 ⟨fun e => h0 (e ▸ hx), h hx⟩) fun x _ _ => bid_nonneg s0 x
    have hTA : ∀ i, (.inl i : Buyer k) ∈ T → i ∉ need k l := by
      intro i hi
      rcases h _ hi with e | ⟨j, hj, e⟩
      · cases e
      · cases e; exact hj
    refine (sum_le_of_loser s0 T l hl h _ subset_rfl hTA).trans ?_
    rw [rest s _ (none_mem_need k l)]
    rcases l with x | r
    · rw [card_need_pair]; simp only [bid]; push_cast; linarith
    · rw [card_need_row]; simp only [bid]; push_cast; linarith [big_le hk]
  · refine le_trans (le_of_eq others.symm) (le_sup' (fun T => ∑ i ∈ T, bid k s i) ?_)
    rw [mem_filter]
    refine ⟨mem_univ _, fun a ha c hc hac => ?_, by simp⟩
    exact (efficient hk s0).1 a (mem_of_mem_erase ha) c (mem_of_mem_erase hc) hac

lemma vickrey_other (hk : 3 ≤ k) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (x : Fin k × Fin k) :
    vickrey (bundle k) (bid k s) (W k) (.inl (some x)) = 1 - s := by
  have others : ∑ i ∈ (W k).erase (.inl (some x)), bid k s i = s + k * k - 1 := by
    rw [sum_erase_eq_sub (by simp [W]), sum_W, total]; simp [bid]
  -- the best coalition without `x` is the pair bidder for `x` with all winners it leaves free
  have best : (univ.filter fun T => Feasible (bundle k) T ∧ (.inl (some x) : Buyer k) ∉ T).sup'
      ⟨∅, empty_mem _ _⟩ (fun T => ∑ i ∈ T, bid k s i) = k * k := by
    apply le_antisymm
    · refine sup'_le _ _ fun T hT => ?_
      rw [mem_filter] at hT
      obtain ⟨-, hT, h0⟩ := hT
      rcases feasible_cases k T hT with h | ⟨l, hl, h⟩
      · refine (sum_le_sum_of_subset_of_nonneg
          (show T ⊆ (W k).erase (.inl (some x)) from
            fun y hy => mem_erase.2 ⟨fun e => h0 (e ▸ hy), h hy⟩)
          fun y _ _ => bid_nonneg s0 y).trans ?_
        rw [others]; linarith
      have hTA : ∀ i, (.inl i : Buyer k) ∈ T → i ∉ need k l := by
        intro i hi
        rcases h _ hi with e | ⟨j, hj, e⟩
        · cases e
        · cases e; exact hj
      refine (sum_le_of_loser s0 T l hl h _ subset_rfl hTA).trans ?_
      rw [rest s _ (none_mem_need k l)]
      rcases l with y | r
      · rw [card_need_pair]; simp only [bid]; push_cast; linarith
      · rw [card_need_row]; simp only [bid]; push_cast; linarith [big_le hk]
    · have mem : top k (.inl x) (need k (.inl x)) ∈
          univ.filter fun T => Feasible (bundle k) T ∧ (.inl (some x) : Buyer k) ∉ T := by
        rw [mem_filter]
        refine ⟨mem_univ _, top_feasible k _ _ subset_rfl, ?_⟩
        simp [top, need, bundle]
      refine le_trans (le_of_eq ?_) (le_sup' (fun T => ∑ i ∈ T, bid k s i) mem)
      rw [sum_top, rest s _ (none_mem_need k _), card_need_pair]
      simp only [bid]; push_cast; ring
  unfold vickrey
  rw [others, best]; ring

/-! ## The price of the quadratic rule -/

/-- Price of buyer `0` when bidding `s`. -/
noncomputable def x0 (k : ℕ) (s : ℝ) : ℝ := (k * s - (k - 2) / 2) / 2

/-- Price of every other winner. -/
noncomputable def y0 (k : ℕ) (s : ℝ) : ℝ := 1 - s + x0 k s / k

noncomputable def price (k : ℕ) (s : ℝ) : Buyer k → ℝ
  | .inl none => x0 k s
  | .inl (some _) => y0 k s
  | .inr _ => 0

/-- The interval of bids on which the formula holds. -/
noncomputable def lower (k : ℕ) : ℝ := (k + 1) * (k - 2) / (2 * k * (k - 1))

lemma lower_lt (hk : 3 ≤ k) : lower k < 1 / 2 := by
  have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold lower
  have h1 : (0 : ℝ) < k - 1 := by linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

lemma lower_pos (hk : 3 ≤ k) : 0 < lower k := by
  have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold lower
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

lemma facts (hk : 3 ≤ k) {s : ℝ} (hl : lower k ≤ s) (hu : s ≤ 1 / 2) :
    0 ≤ x0 k s ∧ x0 k s ≤ s ∧ 0 ≤ y0 k s ∧ y0 k s ≤ 1 ∧ 1 ≤ x0 k s + y0 k s ∧
      x0 k s + k * y0 k s = big k := by
  have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have s0 : 0 < s := lt_of_lt_of_le (lower_pos hk) hl
  have l' : (k + 1) * (k - 2) ≤ s * (2 * k * (k - 1)) := by
    have : (0 : ℝ) < 2 * k * (k - 1) := mul_pos (by linarith) (by linarith)
    unfold lower at hl
    exact (div_le_iff₀ this).1 hl
  -- `x0 (k + 1) ≥ s k`
  have key : s * k ≤ x0 k s * (k + 1) := by unfold x0; nlinarith
  have xk : s ≤ x0 k s * (k + 1) / k := by
    rw [le_div_iff₀ (by positivity)]; exact key
  have x0n : 0 ≤ x0 k s := by
    have : 0 ≤ s * k := mul_nonneg s0.le (by positivity)
    exact nonneg_of_mul_nonneg_left (this.trans key) (by positivity)
  have xs : x0 k s ≤ s := by
    have := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ k - 2 by linarith)
    unfold x0; nlinarith
  have xdiv : x0 k s / k ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ k by linarith) s0.le]
  have xdiv0 : 0 ≤ x0 k s / k := div_nonneg x0n (by positivity)
  have e : x0 k s * (k + 1) / k = x0 k s + x0 k s / k := by
    field_simp
  refine ⟨x0n, xs, ?_, ?_, ?_, ?_⟩
  · unfold y0; linarith
  · unfold y0; linarith
  · unfold y0; rw [e] at xk; linarith
  · unfold y0 big x0; field_simp; ring

lemma sum_row (f : Item k → ℝ) (r : Fin k) : ∑ i ∈ row k r, f i = ∑ c, f (some (r, c)) := by
  unfold row
  rw [sum_image]
  intro a _ b _ h
  simpa using h

lemma sum_need_row (f : Item k → ℝ) (r : Fin k) :
    ∑ i ∈ need k (.inr r), f i = f none + ∑ c, f (some (r, c)) := by
  simp only [need, bundle]
  rw [sum_insert (by simp [row]), sum_row]

lemma price_core (hk : 3 ≤ k) {s : ℝ} (hl : lower k ≤ s) (hu : s ≤ 1 / 2) :
    Core (bundle k) (bid k s) (W k) (price k s) := by
  obtain ⟨x0n, xs, y0n, y1, xy, xky⟩ := facts hk hl hu
  have s0 : 0 ≤ s := le_trans (lower_pos hk).le hl
  have pn : ∀ i ∈ W k, 0 ≤ price k s i := by
    intro i hi
    simp only [W, mem_image, mem_univ, true_and] at hi
    obtain ⟨j, rfl⟩ := hi
    rcases j with _ | x
    · exact x0n
    · exact y0n
  refine ⟨fun C hC => ?_, fun i hi => ?_⟩
  · rcases feasible_cases k C hC with h | ⟨l, hl', h⟩
    · rw [sdiff_eq_empty_iff_subset.2 h, sum_empty]
      exact sum_nonneg fun i hi => pn i (mem_sdiff.1 hi).1
    have only : C \ W k = {.inr l} := by
      ext x
      simp only [mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨hx, hW⟩
        rcases h x hx with e | ⟨i, -, rfl⟩
        · exact e
        · exact absurd (by simp [W]) hW
      · rintro rfl
        exact ⟨hl', by simp [W]⟩
    have sub : (need k l).image Sum.inl ⊆ W k \ C := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      refine mem_sdiff.2 ⟨by simp [W], fun hc => ?_⟩
      rcases h _ hc with e | ⟨j, hj, e⟩
      · cases e
      · cases e; exact hj hi
    rw [only, sum_singleton]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun i hi _ => pn i (mem_sdiff.1 hi).1)
    rw [sum_image (by simp)]
    rcases l with x | r
    · simp only [need, bundle]
      rw [sum_pair (by simp)]
      exact xy
    · rw [sum_need_row]
      simp only [price, bid, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact xky.ge
  · simp only [W, mem_image, mem_univ, true_and] at hi
    obtain ⟨j, rfl⟩ := hi
    rcases j with _ | x
    · exact xs
    · exact y1

/-- The row constraint satisfied by every core point. -/
lemma core_row (hk : 3 ≤ k) {s : ℝ} (q : Buyer k → ℝ) (hq : Core (bundle k) (bid k s) (W k) q)
    (r : Fin k) : big k ≤ q (.inl none) + ∑ c, q (.inl (some (r, c))) := by
  have h := hq.1 _ (top_feasible k (.inr r) _ subset_rfl)
  have a : top k (.inr r) (need k (.inr r)) \ W k = {.inr (.inr r)} := by
    ext x
    rcases x with i | l <;> simp [top, W]
  have b : W k \ top k (.inr r) (need k (.inr r)) = (need k (.inr r)).image Sum.inl := by
    ext x
    rcases x with i | l <;> simp [top, W]
  rw [a, b, sum_singleton, sum_image (by simp), sum_need_row (fun i => q (.inl i))] at h
  exact h

/-- **The quadratic rule's price vector** for every bid `s` in `[lower k, 1/2]`, and uniqueness. -/
theorem quadratic_price (hk : 3 ≤ k) {s : ℝ} (hl : lower k ≤ s) (hu : s ≤ 1 / 2) :
    QuadraticPrice (bundle k) (bid k s) (W k) (price k s) ∧
      ∀ q, QuadraticPrice (bundle k) (bid k s) (W k) q → ∀ i ∈ W k, q i = price k s i := by
  have s0 : 0 ≤ s := le_trans (lower_pos hk).le hl
  have s1 : s ≤ 1 := by linarith
  have k0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    positivity
  obtain ⟨x0n, -, -, -, -, xky⟩ := facts hk hl hu
  have expand : ∀ q : Buyer k → ℝ, dist2 (bundle k) (bid k s) (W k) q =
      (q (.inl none)) ^ 2 + ∑ x, (q (.inl (some x)) - (1 - s)) ^ 2 := by
    intro q
    unfold dist2
    rw [sum_W, sum_items, vickrey_zero hk s0, sub_zero]
    simp only [vickrey_other hk s0 s1]
  have pyth : ∀ q, Core (bundle k) (bid k s) (W k) q →
      dist2 (bundle k) (bid k s) (W k) (price k s) + ∑ i ∈ W k, (q i - price k s i) ^ 2 ≤
        dist2 (bundle k) (bid k s) (W k) q := by
    intro q hq
    set x := x0 k s with hx
    set y := y0 k s with hy
    have rows : (k : ℝ) * big k ≤ k * q (.inl none) + ∑ z, q (.inl (some z)) := by
      have := sum_le_sum fun r (_ : r ∈ univ) => core_row hk q hq r
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Fintype.sum_prod_type (fun z : Fin k × Fin k => q (.inl (some z)))] at this
      exact this
    have cross : 0 ≤ x * (q (.inl none) - x) + ∑ z, (x / k) * (q (.inl (some z)) - y) := by
      have e : x * (q (.inl none) - x) + ∑ z, (x / k) * (q (.inl (some z)) - y) =
          (x / k) * (k * q (.inl none) + ∑ z, q (.inl (some z)) - k * big k) := by
        rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, ← xky]
        push_cast
        field_simp
        ring
      rw [e]
      exact mul_nonneg (div_nonneg x0n (Nat.cast_nonneg k)) (by linarith)
    rw [expand, expand, sum_W, sum_items]
    have eq : ∀ z : Fin k × Fin k, (q (.inl (some z)) - (1 - s)) ^ 2 =
        (y - (1 - s)) ^ 2 + (q (.inl (some z)) - y) ^ 2 +
          2 * ((x / k) * (q (.inl (some z)) - y)) := by
      intro z
      have : y - (1 - s) = x / k := by rw [hy, hx, y0]; ring
      rw [← this]; ring
    simp only [price, ← hx, ← hy]
    rw [sum_congr rfl fun z _ => eq z, sum_add_distrib, sum_add_distrib, ← mul_sum univ
      (fun z => (x / k) * (q (.inl (some z)) - y)) 2]
    nlinarith [cross]
  have opt : QuadraticPrice (bundle k) (bid k s) (W k) (price k s) := by
    refine ⟨price_core hk hl hu, fun q hq => ?_⟩
    have := pyth q hq
    have : 0 ≤ ∑ i ∈ W k, (q i - price k s i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith [pyth q hq]
  refine ⟨opt, fun q hq i hi => ?_⟩
  have h1 := pyth q hq.1
  have h2 := hq.2 _ opt.1
  have h3 : ∑ i ∈ W k, (q i - price k s i) ^ 2 = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
  have h4 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h3 i hi
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

/-! ## The conjecture is false -/

/-- **The ratio of price increase to bid increase is unbounded.** For every `k ≥ 3` there are two
bids of buyer `0`, all else fixed, both winning efficiently, whose quadratic-rule prices differ by
`k / 2` times the difference of the bids, whatever price vectors the rule returns. -/
theorem price_rises_k_half_times_bid (k : ℕ) (hk : 3 ≤ k) :
    ∃ s s' : ℝ, 0 < s ∧ s < s' ∧
      Efficient (bundle k) (bid k s) (W k) ∧ Efficient (bundle k) (bid k s') (W k) ∧
      (∃ p p', QuadraticPrice (bundle k) (bid k s) (W k) p ∧
        QuadraticPrice (bundle k) (bid k s') (W k) p') ∧
      ∀ p p', QuadraticPrice (bundle k) (bid k s) (W k) p →
        QuadraticPrice (bundle k) (bid k s') (W k) p' →
        p' (.inl none) - p (.inl none) = k / 2 * (s' - s) := by
  have l := lower_lt hk
  have l0 := lower_pos hk
  have h1 := quadratic_price hk le_rfl l.le
  have h2 := quadratic_price hk l.le le_rfl
  refine ⟨lower k, 1 / 2, l0, l, efficient hk l0.le, efficient hk (by norm_num),
    ⟨_, _, h1.1, h2.1⟩, fun p p' hp hp' => ?_⟩
  have m : (.inl none : Buyer k) ∈ W k := by simp [W]
  rw [h1.2 p hp _ m, h2.2 p' hp' _ m]
  simp only [price, x0]
  ring

/-- **The conjecture of Abhishek and Hajek is false** (already with 10 winners). -/
theorem conjecture_false :
    ¬ ∀ (s s' : ℝ) (p p' : Buyer 3 → ℝ), 0 ≤ s → s ≤ s' →
      Efficient (bundle 3) (bid 3 s) (W 3) → Efficient (bundle 3) (bid 3 s') (W 3) →
      QuadraticPrice (bundle 3) (bid 3 s) (W 3) p →
      QuadraticPrice (bundle 3) (bid 3 s') (W 3) p' →
      p' (.inl none) - p (.inl none) ≤ s' - s := by
  intro h
  obtain ⟨s, s', s0, ss, e, e', ⟨p, p', hp, hp'⟩, slope⟩ := price_rises_k_half_times_bid 3 le_rfl
  have a := h s s' p p' s0.le ss.le e e' hp hp'
  rw [slope p p' hp hp'] at a
  push_cast at a
  linarith

#print axioms conjecture_false
#print axioms price_rises_k_half_times_bid

end QuadraticCore
