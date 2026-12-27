/-
Refutation of the conjecture of V. Abhishek and B. Hajek, "On the incentive to deviate in
core selecting combinatorial auctions", arXiv:1209.2131 (2012):

  "we conjecture that the price paid by a winning buyer increases no faster than the bid,
   as in a first price auction."
  "We conjecture that the MID smaller than one is true in general for the quadratic
   payment rule."

Model (Section II of the paper): single-parameter buyers, buyer `i` bids `b i` for the bundle
`S i`; winners are efficient; Vickrey prices (eq. (2)); core constraints `p(W \ C) ≥ b(C \ W)`
for every feasible coalition `C`, together with `p ≤ b`; the quadratic rule takes the core
point closest to the Vickrey vector.

Counterexample: 8 items, 28 buyers, 7 winners. The price of winner 0 is `15 + 6t/5` when the
bid is `18 + t`, `t ∈ [0, 1/2]`: the marginal incentive to deviate is `6/5 > 1`.
-/
import Mathlib

open Finset

namespace CoreMID

section General

variable {I B : Type} [Fintype B] [DecidableEq I] [DecidableEq B]

/-- A coalition is feasible if its bundles are pairwise disjoint. -/
def Feasible (S : B → Finset I) (C : Finset B) : Prop :=
  ∀ i ∈ C, ∀ k ∈ C, i ≠ k → Disjoint (S i) (S k)

instance (S : B → Finset I) (C : Finset B) : Decidable (Feasible S C) := by
  unfold Feasible; infer_instance

/-- `W` is the unique efficient set of winners. -/
def UniqueWinners (S : B → Finset I) (b : B → ℝ) (W : Finset B) : Prop :=
  Feasible S W ∧ ∀ T, Feasible S T → T ≠ W → ∑ i ∈ T, b i < ∑ i ∈ W, b i

/-- The feasible coalitions without buyer `j`. -/
def without (S : B → Finset I) (j : B) : Finset (Finset B) :=
  univ.filter fun T => Feasible S T ∧ j ∉ T

lemma without_nonempty (S : B → Finset I) (j : B) : (without S j).Nonempty :=
  ⟨∅, mem_filter.2 ⟨mem_univ _, fun i hi => absurd hi (notMem_empty i), notMem_empty j⟩⟩

/-- The Vickrey price, equation (2) of the paper. -/
noncomputable def vickrey (S : B → Finset I) (b : B → ℝ) (W : Finset B) (j : B) : ℝ :=
  (without S j).sup' (without_nonempty S j) (fun T => ∑ i ∈ T, b i) - ∑ i ∈ W.erase j, b i

/-- The core region for reported bids `b` and winners `W`. -/
def InCore (S : B → Finset I) (b : B → ℝ) (W : Finset B) (p : B → ℝ) : Prop :=
  (∀ C, Feasible S C → ∑ i ∈ C \ W, b i ≤ ∑ i ∈ W \ C, p i) ∧ ∀ i ∈ W, p i ≤ b i

/-- Squared Euclidean distance to the Vickrey vector, over the winners. -/
noncomputable def dist2 (S : B → Finset I) (b : B → ℝ) (W : Finset B) (p : B → ℝ) : ℝ :=
  ∑ i ∈ W, (p i - vickrey S b W i) ^ 2

/-- `p` is a price vector chosen by the quadratic core-selecting rule. -/
def IsQuadraticPrice (S : B → Finset I) (b : B → ℝ) (W : Finset B) (p : B → ℝ) : Prop :=
  InCore S b W p ∧ ∀ q, InCore S b W q → dist2 S b W p ≤ dist2 S b W q

end General

/-- The printed conjecture: a winner's quadratic price increases no faster than the bid. -/
def Conjecture : Prop :=
  ∀ (I B : Type) [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    (S : B → Finset I) (b b' : B → ℝ) (W : Finset B) (j : B), j ∈ W →
    (∀ i, 0 ≤ b i) → (∀ i, i ≠ j → b' i = b i) → b j < b' j →
    UniqueWinners S b W → UniqueWinners S b' W →
    ∀ p p', IsQuadraticPrice S b W p → IsQuadraticPrice S b' W p' →
      p' j - p j ≤ b' j - b j

/-! ### The counterexample -/

/-- Losing bidders: bundles containing item 0 and one or two further winner items. -/
abbrev Loser : Type := {s : Finset (Fin 7) // (0 : Fin 7) ∈ s ∧ (s.card = 2 ∨ s.card = 3)}

abbrev Buyer : Type := Fin 7 ⊕ Loser

/-- Item `none` is shared by all losing bundles. -/
def bundle : Buyer → Finset (Option (Fin 7))
  | .inl i => {some i}
  | .inr s => insertNone s.1

noncomputable def bid (t : ℝ) : Buyer → ℝ
  | .inl i => if i = 0 then 18 + t else 20
  | .inr s => if s.1.card = 2 then 19 else 27

def win : Finset Buyer := univ.map ⟨Sum.inl, Sum.inl_injective⟩

noncomputable def price (t : ℝ) : Buyer → ℝ
  | .inl i => if i = 0 then 15 + 6 * t / 5 else 6 - 3 * t / 5
  | .inr _ => 0

noncomputable def vic (t : ℝ) (i : Fin 7) : ℝ := if i = 0 then 0 else 1 - t

lemma sum_win (f : Buyer → ℝ) : ∑ i ∈ win, f i = ∑ i : Fin 7, f (.inl i) := by
  simp [win, sum_map]

lemma bid_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Buyer) : 0 ≤ bid t x := by
  rcases x with i | s <;> simp only [bid] <;> split_ifs <;> linarith

lemma feasible_win : Feasible bundle win := by
  intro x hx y hy hxy
  simp only [win, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := hy
  simp only [bundle, disjoint_singleton, ne_eq, Option.some.injEq]
  exact fun h => hxy (h ▸ rfl)

/-- A feasible coalition consists of winners only, or of one loser and winners outside
its bundle. -/
lemma feasible_cases (T : Finset Buyer) (hT : Feasible bundle T) :
    (∃ A : Finset (Fin 7), T = A.map ⟨Sum.inl, Sum.inl_injective⟩) ∨
    ∃ (s : Loser) (A : Finset (Fin 7)), Disjoint A s.1 ∧
      T = insert (.inr s) (A.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  let A : Finset (Fin 7) := univ.filter fun i => Sum.inl i ∈ T
  by_cases h : ∃ s : Loser, Sum.inr s ∈ T
  · obtain ⟨s, hs⟩ := h
    refine Or.inr ⟨s, A, ?_, ?_⟩
    · rw [disjoint_left]
      intro i hi his
      have hi' : Sum.inl i ∈ T := (mem_filter.1 hi).2
      have := hT _ hi' _ hs (by simp)
      simp only [bundle, disjoint_singleton_left] at this
      exact this (mem_insertNone.2 (by simpa using his))
    · ext x
      rcases x with i | s'
      · simp [A]
      · simp only [mem_insert, Sum.inr.injEq, mem_map, Function.Embedding.coeFn_mk,
          reduceCtorEq, and_false, exists_false, or_false]
        constructor
        · intro hs'
          by_contra hne
          have := hT _ hs' _ hs (by simpa using hne)
          exact disjoint_left.1 this (none_mem_insertNone) none_mem_insertNone
        · rintro rfl; exact hs
  · refine Or.inl ⟨A, ?_⟩
    ext x
    rcases x with i | s
    · simp [A]
    · simp only [mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
        iff_false]
      exact fun hs => h ⟨s, hs⟩

lemma sum_inl (t : ℝ) (A : Finset (Fin 7)) :
    ∑ x ∈ A.map ⟨Sum.inl, Sum.inl_injective⟩, bid t x
      = ∑ i ∈ A, (if i = 0 then 18 + t else 20) := by
  simp [sum_map, bid]

lemma sum_ins (t : ℝ) (s : Loser) (A : Finset (Fin 7)) :
    ∑ x ∈ insert (Sum.inr s) (A.map ⟨Sum.inl, Sum.inl_injective⟩), bid t x
      = (if s.1.card = 2 then 19 else 27) + ∑ i ∈ A, (if i = 0 then 18 + t else 20) := by
  rw [sum_insert (by simp), sum_inl]
  rfl

/-- Total winning bids on a set of winner items. -/
lemma sum_bids (t : ℝ) (A : Finset (Fin 7)) :
    ∑ i ∈ A, (if i = 0 then (18 : ℝ) + t else 20)
      = 20 * A.card - if (0 : Fin 7) ∈ A then 2 - t else 0 := by
  have : ∀ i : Fin 7, (if i = 0 then (18 : ℝ) + t else 20)
      = 20 - (if i = 0 then 2 - t else 0) := by
    intro i; split_ifs <;> ring
  simp only [this, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
  ring

lemma card_disj (A s : Finset (Fin 7)) (h : Disjoint A s) : A.card + s.card ≤ 7 := by
  rw [← card_union_of_disjoint h]
  simpa using card_le_univ (A ∪ s)

lemma unique_winners (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    UniqueWinners bundle (bid t) win := by
  refine ⟨feasible_win, fun T hT hne => ?_⟩
  have hW : ∑ i ∈ win, bid t i = 138 + t := by
    rw [sum_win]
    simp only [bid]
    rw [sum_bids]; simp; ring
  rw [hW]
  rcases feasible_cases T hT with ⟨A, rfl⟩ | ⟨s, A, hd, rfl⟩
  · have hA : A.card < 7 := by
      have hle : A.card ≤ 7 := by simpa using card_le_univ A
      refine lt_of_le_of_ne hle fun h => hne ?_
      have : A = univ := card_eq_iff_eq_univ A |>.1 (by simpa using h)
      subst this; rfl
    rw [sum_inl, sum_bids]
    have : (A.card : ℝ) ≤ 6 := by exact_mod_cast (by omega : A.card ≤ 6)
    split_ifs <;> linarith
  · have h0A : (0 : Fin 7) ∉ A := fun h => disjoint_left.1 hd h s.2.1
    have hc := card_disj A s.1 hd
    rw [sum_ins, sum_bids, ite_eq_right h0A]
    rcases s.2.2 with h | h
    · have : (A.card : ℝ) ≤ 5 := by exact_mod_cast (by omega : A.card ≤ 5)
      rw [ite_eq_left h]; linarith
    · have : (A.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : A.card ≤ 4)
      rw [ite_eq_right (by omega)]; linarith

/-- The bidder for items `0` and `k`. -/
def pairL (k : Fin 7) (hk : k ≠ 0) : Loser :=
  ⟨{0, k}, by simp, Or.inl (card_pair hk.symm)⟩

lemma vickrey_eq (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (j : Fin 7) :
    vickrey bundle (bid t) win (.inl j) = vic t j := by
  have herase : ∑ i ∈ win.erase (.inl j), bid t i = 138 + t - bid t (.inl j) := by
    have hj : (Sum.inl j : Buyer) ∈ win := by simp [win]
    rw [sum_erase_eq_sub hj, sum_win]
    simp only [bid]
    rw [sum_bids]; simp; ring
  have key : (without bundle (.inl j)).sup' (without_nonempty _ _) (fun T => ∑ i ∈ T, bid t i)
      = if j = 0 then 120 else 119 := by
    apply le_antisymm
    · refine sup'_le _ _ fun T hT => ?_
      obtain ⟨hf, hj⟩ := (mem_filter.1 hT).2
      rcases feasible_cases T hf with ⟨A, rfl⟩ | ⟨s, A, hd, rfl⟩
      · have hjA : j ∉ A := by simpa using hj
        have hA : A.card ≤ 6 := by
          have := card_disj A {j} (disjoint_singleton_right.2 hjA)
          rw [card_singleton] at this
          omega
        have : (A.card : ℝ) ≤ 6 := by exact_mod_cast hA
        rw [sum_inl, sum_bids]
        by_cases hj0 : j = 0
        · rw [ite_eq_left hj0, ite_eq_right (hj0 ▸ hjA)]; linarith
        · rw [ite_eq_right hj0]
          split_ifs with h
          · linarith
          · have h5 : A.card ≤ 5 := by
              have hd2 : Disjoint A {0, j} := by
                rw [disjoint_insert_right, disjoint_singleton_right]; exact ⟨h, hjA⟩
              have := card_disj A _ hd2
              rw [card_pair (Ne.symm hj0)] at this
              omega
            have : (A.card : ℝ) ≤ 5 := by exact_mod_cast h5
            linarith
      · have h0A : (0 : Fin 7) ∉ A := fun h => disjoint_left.1 hd h s.2.1
        have hjA : j ∉ A := by
          intro h; apply hj; exact mem_insert_of_mem (mem_map_of_mem _ h)
        have hc := card_disj A s.1 hd
        have h5 : A.card ≤ 5 := by rcases s.2.2 with h | h <;> omega
        have : (A.card : ℝ) ≤ 5 := by exact_mod_cast h5
        rw [sum_ins, sum_bids, ite_eq_right h0A]
        rcases s.2.2 with h | h
        · rw [ite_eq_left h]; split_ifs <;> linarith
        · have : (A.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : A.card ≤ 4)
          rw [ite_eq_right (by omega)]; split_ifs <;> linarith
    · by_cases hj0 : j = 0
      · rw [ite_eq_left hj0]
        have hmem : (univ.erase j).map ⟨Sum.inl, Sum.inl_injective⟩ ∈ without bundle (.inl j) := by
          refine mem_filter.2 ⟨mem_univ _, ?_, by simp⟩
          intro x hx y hy hxy
          have sub : (univ.erase j).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ win :=
            map_subset_map.2 (erase_subset _ _)
          exact feasible_win x (sub hx) y (sub hy) hxy
        refine le_trans (le_of_eq ?_) (le_sup' (fun T => ∑ i ∈ T, bid t i) hmem)
        rw [sum_inl, sum_bids, ite_eq_right (by simp [hj0]), card_erase_of_mem (mem_univ _)]
        norm_num
      · rw [ite_eq_right hj0]
        set s := pairL j hj0 with hs
        set A : Finset (Fin 7) := univ \ {0, j} with hA
        have hmem : insert (Sum.inr s) (A.map ⟨Sum.inl, Sum.inl_injective⟩)
            ∈ without bundle (.inl j) := by
          refine mem_filter.2 ⟨mem_univ _, ?_, by simp [hA]⟩
          have hdis : ∀ i ∈ A, Disjoint (bundle (.inl i)) (bundle (.inr s)) := by
            intro i hi
            simp only [bundle, disjoint_singleton_left, mem_insertNone, Option.mem_def,
              Option.some.injEq, forall_eq']
            exact (mem_sdiff.1 hi).2
          intro x hx y hy hxy
          rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
          · exact absurd rfl hxy
          · obtain ⟨i, hi, rfl⟩ := mem_map.1 hy
            exact (hdis i hi).symm
          · obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
            exact hdis i hi
          · have sub : A.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ win :=
              map_subset_map.2 (subset_univ _)
            exact feasible_win x (sub hx) y (sub hy) hxy
        refine le_trans (le_of_eq ?_) (le_sup' (fun T => ∑ i ∈ T, bid t i) hmem)
        have hcard : A.card = 5 := by
          rw [hA, card_sdiff_of_subset (subset_univ _), card_pair (Ne.symm hj0)]; simp
        have h2 : s.1.card = 2 := card_pair (Ne.symm hj0)
        rw [sum_ins, sum_bids, ite_eq_left h2, ite_eq_right (show (0 : Fin 7) ∉ A by simp [hA]), hcard]
        norm_num
  unfold vickrey
  rw [key, herase]
  simp only [bid, vic]
  split_ifs <;> ring

/-- Multiplier of the core constraint of a three-item losing bid. -/
noncomputable def lam (t : ℝ) : ℝ := (25 + 2 * t) / 25

def triples : Finset (Finset (Fin 7)) :=
  (univ.powersetCard 3).filter fun s => (0 : Fin 7) ∈ s

lemma price_sum_triple (t : ℝ) (s : Finset (Fin 7)) (hs : s ∈ triples) :
    ∑ i ∈ s, price t (.inl i) = 27 := by
  obtain ⟨h3, h0⟩ := mem_filter.1 hs
  have hc : s.card = 3 := (mem_powersetCard.1 h3).2
  rw [← add_sum_erase s _ h0]
  have : ∑ i ∈ s.erase 0, price t (.inl i) = 2 * (6 - 3 * t / 5) := by
    rw [sum_congr rfl (g := fun _ => 6 - 3 * t / 5)
      (fun i hi => by simp [price, (mem_erase.1 hi).1])]
    simp [card_erase_of_mem h0, hc]
    ring
  rw [this]; simp [price]; ring

/-- Stationarity: `price - vickrey = λ ∑ (indicators of the tight constraints)`. -/
lemma stationarity (t : ℝ) (d : Fin 7 → ℝ) :
    ∑ i, (price t (.inl i) - vic t i) * d i = lam t * ∑ s ∈ triples, ∑ i ∈ s, d i := by
  have e : triples = {{0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,1,6}, {0,2,3}, {0,2,4},
      {0,2,5}, {0,2,6}, {0,3,4}, {0,3,5}, {0,3,6}, {0,4,5}, {0,4,6}, {0,5,6}} := by decide
  rw [e]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  repeat rw [sum_singleton]
  simp [Fin.sum_univ_succ, price, vic, lam, show ∀ k : Fin 6, k.succ ≠ 0 from Fin.succ_ne_zero]
  ring

/-- The core constraint of loser `s`. -/
lemma core_loser (t : ℝ) (q : Buyer → ℝ) (hq : InCore bundle (bid t) win q) (s : Loser) :
    (if s.1.card = 2 then (19 : ℝ) else 27) ≤ ∑ i ∈ s.1, q (.inl i) := by
  set A : Finset (Fin 7) := univ \ s.1 with hA
  have hf : Feasible bundle (insert (Sum.inr s) (A.map ⟨Sum.inl, Sum.inl_injective⟩)) := by
    have hdis : ∀ i ∈ A, Disjoint (bundle (.inl i)) (bundle (.inr s)) := by
      intro i hi
      simp only [bundle, disjoint_singleton_left, mem_insertNone, Option.mem_def,
        Option.some.injEq, forall_eq']
      exact (mem_sdiff.1 hi).2
    intro x hx y hy hxy
    rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
    · exact absurd rfl hxy
    · obtain ⟨i, hi, rfl⟩ := mem_map.1 hy
      exact (hdis i hi).symm
    · obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      exact hdis i hi
    · have sub : A.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ win := map_subset_map.2 (subset_univ _)
      exact feasible_win x (sub hx) y (sub hy) hxy
  have h := hq.1 _ hf
  have e1 : insert (Sum.inr s) (A.map ⟨Sum.inl, Sum.inl_injective⟩) \ win = {Sum.inr s} := by
    ext x; rcases x with i | s' <;> simp [win]
  have e2 : win \ insert (Sum.inr s) (A.map ⟨Sum.inl, Sum.inl_injective⟩)
      = s.1.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; rcases x with i | s' <;> simp [win, hA]
  rw [e1, e2, sum_singleton, sum_map] at h
  exact h

lemma price_in_core (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    InCore bundle (bid t) win (price t) := by
  have hle : ∀ i ∈ win, price t i ≤ bid t i := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.1 hx
    simp only [Function.Embedding.coeFn_mk, price, bid]
    split_ifs <;> linarith
  have hnn : ∀ i : Fin 7, 0 ≤ price t (.inl i) := by
    intro i; simp only [price]; split_ifs <;> linarith
  refine ⟨fun C hC => ?_, hle⟩
  rcases feasible_cases C hC with ⟨A, rfl⟩ | ⟨s, A, hd, rfl⟩
  · have : A.map ⟨Sum.inl, Sum.inl_injective⟩ \ win = ∅ :=
      sdiff_eq_empty_iff_subset.2 (map_subset_map.2 (subset_univ _))
    rw [this, sum_empty]
    refine sum_nonneg fun x hx => ?_
    obtain ⟨i, _, rfl⟩ := mem_map.1 (mem_sdiff.1 hx).1
    exact hnn i
  · have e1 : insert (Sum.inr s) (A.map ⟨Sum.inl, Sum.inl_injective⟩) \ win = {Sum.inr s} := by
      ext x; rcases x with i | s' <;> simp [win]
    have e2 : win \ insert (Sum.inr s) (A.map ⟨Sum.inl, Sum.inl_injective⟩)
        = (univ \ A).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; rcases x with i | s' <;> simp [win]
    rw [e1, e2, sum_singleton, sum_map]
    have hsub : s.1 ⊆ univ \ A := fun i hi =>
      mem_sdiff.2 ⟨mem_univ _, fun h => disjoint_left.1 hd h hi⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnn i)
    show (if s.1.card = 2 then (19 : ℝ) else 27) ≤ ∑ i ∈ s.1, price t (.inl i)
    rcases s.2.2 with h | h
    · rw [ite_eq_left h]
      obtain ⟨a, b, hab, e⟩ := card_eq_two.1 h
      have h0s : (0 : Fin 7) ∈ s.1 := s.2.1
      have : ∑ i ∈ s.1, price t (.inl i) = (15 + 6 * t / 5) + (6 - 3 * t / 5) := by
        rw [← add_sum_erase s.1 _ h0s]
        have : ∑ i ∈ s.1.erase 0, price t (.inl i) = 6 - 3 * t / 5 := by
          rw [sum_congr rfl (g := fun _ => 6 - 3 * t / 5)
            (fun i hi => by simp [price, (mem_erase.1 hi).1])]
          simp [card_erase_of_mem h0s, h]
        rw [this]; simp [price]
      rw [this]; linarith
    · rw [ite_eq_right (by omega), price_sum_triple t s.1]
      exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h⟩, s.2.1⟩

/-- Strong form of optimality: the Pythagorean inequality of the projection. -/
lemma pythagoras (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (q : Buyer → ℝ)
    (hq : InCore bundle (bid t) win q) :
    dist2 bundle (bid t) win (price t) + ∑ i : Fin 7, (q (.inl i) - price t (.inl i)) ^ 2
      ≤ dist2 bundle (bid t) win q := by
  have hd : ∀ p : Buyer → ℝ, dist2 bundle (bid t) win p
      = ∑ i : Fin 7, (p (.inl i) - vic t i) ^ 2 := by
    intro p
    unfold dist2
    rw [sum_win]
    exact sum_congr rfl fun i _ => by rw [vickrey_eq t h0 h1]
  have expand : ∑ i : Fin 7, (q (.inl i) - vic t i) ^ 2
      = ∑ i : Fin 7, (price t (.inl i) - vic t i) ^ 2
        + ∑ i : Fin 7, (q (.inl i) - price t (.inl i)) ^ 2
        + 2 * ∑ i : Fin 7, (price t (.inl i) - vic t i) * (q (.inl i) - price t (.inl i)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have cross : 0 ≤ ∑ i : Fin 7, (price t (.inl i) - vic t i) * (q (.inl i) - price t (.inl i)) := by
    rw [stationarity t (fun i => q (.inl i) - price t (.inl i))]
    refine mul_nonneg (by unfold lam; linarith) (sum_nonneg fun s hs => ?_)
    rw [sum_sub_distrib, price_sum_triple t s hs]
    obtain ⟨h3, h0s⟩ := mem_filter.1 hs
    have hc : s.card = 3 := (mem_powersetCard.1 h3).2
    have := core_loser t q hq ⟨s, h0s, Or.inr hc⟩
    rw [ite_eq_right (show ¬ s.card = 2 by omega)] at this
    linarith
  rw [hd, hd, expand]
  linarith

theorem price_is_quadratic (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    IsQuadraticPrice bundle (bid t) win (price t) := by
  refine ⟨price_in_core t h0 h1, fun q hq => ?_⟩
  have := pythagoras t h0 h1 q hq
  have : 0 ≤ ∑ i : Fin 7, (q (.inl i) - price t (.inl i)) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The quadratic rule's winner prices are unique, so no tie-breaking can rescue the claim. -/
theorem quadratic_price_unique (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (p : Buyer → ℝ)
    (hp : IsQuadraticPrice bundle (bid t) win p) (i : Fin 7) :
    p (.inl i) = price t (.inl i) := by
  have a := pythagoras t h0 h1 p hp.1
  have b := hp.2 _ (price_in_core t h0 h1)
  have c : ∑ i : Fin 7, (p (.inl i) - price t (.inl i)) ^ 2 = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
  have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 c i (mem_univ _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- On the whole interval the price of winner `0` rises `6/5` times as fast as the bid. -/
theorem mid_six_fifths (t t' : ℝ) (h0 : 0 ≤ t) (h : t ≤ t') (h1 : t' ≤ 1 / 2)
    (p p' : Buyer → ℝ) (hp : IsQuadraticPrice bundle (bid t) win p)
    (hp' : IsQuadraticPrice bundle (bid t') win p') :
    p' (.inl 0) - p (.inl 0) = 6 / 5 * (bid t' (.inl 0) - bid t (.inl 0)) := by
  rw [quadratic_price_unique t h0 (le_trans h h1) p hp,
    quadratic_price_unique t' (le_trans h0 h) h1 p' hp']
  simp [price, bid]; ring

theorem not_conjecture : ¬ Conjecture := by
  intro C
  have key := C (Option (Fin 7)) Buyer bundle (bid 0) (bid (1 / 2)) win (.inl 0)
    (by simp [win]) (bid_nonneg le_rfl)
    (by
      rintro (i | s) hi
      · have : i ≠ 0 := fun h => hi (by rw [h])
        simp [bid, this]
      · rfl)
    (by norm_num [bid])
    (unique_winners 0 le_rfl (by norm_num))
    (unique_winners (1 / 2) (by norm_num) le_rfl)
    (price 0) (price (1 / 2))
    (price_is_quadratic 0 le_rfl (by norm_num))
    (price_is_quadratic (1 / 2) (by norm_num) le_rfl)
  norm_num [price, bid] at key

end CoreMID

#print axioms CoreMID.not_conjecture
#print axioms CoreMID.mid_six_fifths
