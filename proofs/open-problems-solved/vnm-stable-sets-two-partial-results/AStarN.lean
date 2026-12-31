import StableSets

/-!
Theorem A*(n) for every `n ≥ 5` (ASTAR.md of the referee, sha256 0dddec46…).
Units of `1/m²` with `m = n - 1`, so that `v N = m²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace VNM.AStarN

variable {n : ℕ}

/-- `m = n - 1`. -/
def m (n : ℕ) : ℝ := (n : ℝ) - 1

/-- `0` at `i`, `m` elsewhere. -/
def P (i : Fin n) : Fin n → ℝ := fun t => if t = i then 0 else m n

/-- `m - 2` at `i`, `m` at `j` and `k`, `m - 1` elsewhere. -/
def Q (i j k : Fin n) : Fin n → ℝ :=
  fun t => if t = i then m n - 2 else if t = j ∨ t = k then m n else m n - 1

/-- The set `A*(n)`. -/
def A (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∃ i, x = P i) ∨ ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x = Q i j k}

/-- The hypotheses on the game. -/
structure Near (v : Finset (Fin n) → ℝ) : Prop where
  one : ∀ i, v {i} = 0
  all : v univ = m n ^ 2
  co : ∀ S : Finset (Fin n), S.card + 1 = n → v S = m n ^ 2
  two : ∀ S : Finset (Fin n), S.card = 2 → 2 * m n - 2 ≤ v S ∧ v S < 2 * m n - 1
  three : ∀ S : Finset (Fin n), S.card = 3 → S.card + 2 ≤ n → v S < 3 * m n - 1
  big : ∀ S : Finset (Fin n), 4 ≤ S.card → S.card + 2 ≤ n → v S < S.card * m n

lemma m4 (hn : 5 ≤ n) : 4 ≤ m n := by
  unfold m
  have : (5 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma sum_ite_one (i : Fin n) (c : ℝ) : ∑ t, (if t = i then c else 0) = c := by
  rw [sum_ite_eq' univ i (fun _ => c), if_pos (mem_univ _)]

lemma sum_P (i : Fin n) : ∑ t, P i t = m n ^ 2 := by
  have : ∀ t, P i t = m n - (if t = i then m n else 0) := fun t => by
    unfold P; split_ifs <;> ring
  rw [sum_congr rfl fun t _ => this t, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    sum_ite_one, nsmul_eq_mul]
  unfold m; ring

lemma sum_Q {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∑ t, Q i j k t = m n ^ 2 := by
  have : ∀ t, Q i j k t = (m n - 1) - (if t = i then 1 else 0) + (if t = j then 1 else 0) +
      (if t = k then 1 else 0) := fun t => by
    unfold Q
    by_cases a : t = i
    · subst a; rw [if_pos rfl, if_pos rfl, if_neg ij, if_neg ik]; ring
    by_cases b : t = j
    · subst b; rw [if_neg a, if_pos (Or.inl rfl), if_neg a, if_pos rfl, if_neg jk]; ring
    by_cases c : t = k
    · subst c; rw [if_neg a, if_pos (Or.inr rfl), if_neg a, if_neg b, if_pos rfl]; ring
    rw [if_neg a, if_neg (not_or.2 ⟨b, c⟩), if_neg a, if_neg b, if_neg c]; ring
  rw [sum_congr rfl fun t _ => this t, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, sum_ite_one, sum_ite_one, sum_ite_one, nsmul_eq_mul]
  unfold m; ring

lemma nonneg_of (hn : 5 ≤ n) {x : Fin n → ℝ} (hx : x ∈ A n) (t : Fin n) : 0 ≤ x t := by
  have := m4 hn
  rcases hx with ⟨i, rfl⟩ | ⟨i, j, k, _, _, _, rfl⟩
  · unfold P; split_ifs <;> linarith
  · unfold Q; split_ifs <;> linarith

lemma sum_of {x : Fin n → ℝ} (hx : x ∈ A n) : ∑ t, x t = m n ^ 2 := by
  rcases hx with ⟨i, rfl⟩ | ⟨i, j, k, ij, ik, jk, rfl⟩
  · exact sum_P i
  · exact sum_Q ij ik jk

/-- Each point has at least two entries `≥ m`. -/
lemma two_top (hn : 5 ≤ n) {y : Fin n → ℝ} (hy : y ∈ A n) :
    ∃ a b : Fin n, a ≠ b ∧ m n ≤ y a ∧ m n ≤ y b := by
  rcases hy with ⟨i, rfl⟩ | ⟨i, j, k, ij, ik, jk, rfl⟩
  · have : 1 < (univ.erase i).card := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 this
    refine ⟨a, b, ab, ?_, ?_⟩
    · unfold P; rw [if_neg (mem_erase.1 ha).1]
    · unfold P; rw [if_neg (mem_erase.1 hb).1]
  · refine ⟨j, k, jk, ?_, ?_⟩
    · unfold Q; rw [if_neg ij.symm, if_pos (Or.inl rfl)]
    · unfold Q; rw [if_neg ik.symm, if_pos (Or.inr rfl)]

/-- Each point has at most one entry `< m - 1`. -/
lemma one_low (hn : 5 ≤ n) {y : Fin n → ℝ} (hy : y ∈ A n) {a b : Fin n} (ha : y a < m n - 1)
    (hb : y b < m n - 1) : a = b := by
  have := m4 hn
  rcases hy with ⟨i, rfl⟩ | ⟨i, j, k, _, _, _, rfl⟩
  · have key : ∀ t : Fin n, P i t < m n - 1 → t = i := fun t h => by
      by_contra c
      unfold P at h; rw [if_neg c] at h; linarith
    rw [key a ha, key b hb]
  · have key : ∀ t : Fin n, Q i j k t < m n - 1 → t = i := fun t h => by
      by_contra c
      unfold Q at h; rw [if_neg c] at h; split_ifs at h <;> linarith
    rw [key a ha, key b hb]

lemma no_dom (hn : 5 ≤ n) {v : Finset (Fin n) → ℝ} (H : Near v) {x y : Fin n → ℝ}
    (hx : x ∈ A n) (hy : y ∈ A n) : ¬ Dominates v x y := by
  rintro ⟨S, ne, le, lt⟩
  have hm := m4 hn
  have k1 : 0 < S.card := card_pos.2 ne
  have kn : S.card ≤ n := by simpa using card_le_univ S
  have y0 := nonneg_of hn hy
  -- size one and the grand coalition
  have k2 : 2 ≤ S.card := by
    by_contra c
    obtain ⟨i, rfl⟩ := card_eq_one.1 (show S.card = 1 by omega)
    rw [sum_singleton, H.one] at le
    linarith [lt i (mem_singleton_self i), y0 i]
  have kN : S.card ≠ n := fun c => by
    have e : S = univ := eq_univ_of_card S (by rw [c, Fintype.card_fin])
    have := sum_lt_sum_of_nonempty ne lt
    rw [e, sum_of hx, sum_of hy] at this
    exact lt_irrefl _ this
  rcases hx with ⟨i, rfl⟩ | ⟨i, j, k, ij, ik, jk, rfl⟩
  · -- `x` of type `P`
    have val : ∀ t ∈ S, P i t = m n := fun t ht => by
      unfold P
      split_ifs with c
      · have := lt t ht
        unfold P at this
        rw [if_pos c] at this
        linarith [y0 t]
      · rfl
    rw [sum_congr rfl val, sum_const, nsmul_eq_mul] at le
    by_cases co : S.card + 1 = n
    · obtain ⟨a, b, ab, ha, hb⟩ := two_top hn hy
      have out : Sᶜ.card = 1 := by rw [card_compl, Fintype.card_fin]; omega
      obtain ⟨c, hc⟩ := card_eq_one.1 out
      have inS : ∀ t : Fin n, m n ≤ y t → t = c := fun t h => by
        have : t ∈ Sᶜ := mem_compl.2 fun ht => by
          have := lt t ht
          rw [val t ht] at this
          linarith
        rwa [hc, mem_singleton] at this
      exact ab ((inS a ha).trans (inS b hb).symm)
    have small : S.card + 2 ≤ n := by omega
    rcases (show S.card = 2 ∨ S.card = 3 ∨ 4 ≤ S.card by omega) with c | c | c
    · have := (H.two S c).2
      rw [c] at le; push_cast at le; linarith
    · have := H.three S c small
      rw [c] at le; push_cast at le; linarith
    · exact absurd le (not_le.2 (H.big S c small))
  -- `x` of type `Q`
  have vi : Q i j k i = m n - 2 := by unfold Q; rw [if_pos rfl]
  have vj : Q i j k j = m n := by unfold Q; rw [if_neg ij.symm, if_pos (Or.inl rfl)]
  have vk : Q i j k k = m n := by unfold Q; rw [if_neg ik.symm, if_pos (Or.inr rfl)]
  have vo : ∀ t, t ≠ i → t ≠ j → t ≠ k → Q i j k t = m n - 1 := fun t a b c => by
    unfold Q; rw [if_neg a, if_neg (not_or.2 ⟨b, c⟩)]
  have top : ∀ t, Q i j k t ≤ m n := fun t => by unfold Q; split_ifs <;> linarith
  by_cases iS : i ∈ S
  · have yi := lt i iS
    rw [vi] at yi
    obtain ⟨t, ht, ti⟩ := exists_mem_ne (show 1 < S.card by omega) i
    have yt := lt t ht
    rcases hy with ⟨a, rfl⟩ | ⟨a, b, c, ab, ac, bc, rfl⟩
    · have ai : i = a := by
        by_contra c
        unfold P at yi; rw [if_neg c] at yi; linarith
      have : P a t = m n := by unfold P; rw [if_neg (ai ▸ ti)]
      linarith [top t]
    · have : m n - 2 ≤ Q a b c i := by unfold Q; split_ifs <;> linarith
      linarith
  have noti : ∀ t ∈ S, t ≠ i := fun t ht e => iS (e ▸ ht)
  -- at most one player of `S` gets `m - 1`
  have one : ∀ a ∈ S, ∀ b ∈ S, a ≠ j → a ≠ k → b ≠ j → b ≠ k → a = b := by
    intro a ha b hb aj ak bj bk
    have p := lt a ha
    have q := lt b hb
    rw [vo a (noti a ha) aj ak] at p
    rw [vo b (noti b hb) bj bk] at q
    exact one_low hn hy p q
  have jS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * m n - 1 ≤ Q i j k a + Q i j k b := by
    intro a ha b hb ab
    have low : ∀ t ∈ S, m n - 1 ≤ Q i j k t := fun t ht => by
      unfold Q; rw [if_neg (noti t ht)]; split_ifs <;> linarith
    have : (a = j ∨ a = k) ∨ (b = j ∨ b = k) := by
      by_contra c
      rw [not_or, not_or, not_or] at c
      exact ab (one a ha b hb c.1.1 c.1.2 c.2.1 c.2.2)
    rcases this with h | h
    · have : Q i j k a = m n := by
        rcases h with h | h <;> rw [h]
        exacts [vj, vk]
      linarith [low b hb]
    · have : Q i j k b = m n := by
        rcases h with h | h <;> rw [h]
        exacts [vj, vk]
      linarith [low a ha]
  have sub : S.card ≤ 3 := by
    have c1 : (S \ {j, k}).card ≤ 1 := card_le_one.2 fun a ha b hb => by
      rw [mem_sdiff, mem_insert, mem_singleton, not_or] at ha hb
      exact one a ha.1 b hb.1 ha.2.1 ha.2.2 hb.2.1 hb.2.2
    have c2 : ({j, k} : Finset (Fin n)).card ≤ 2 := card_le_two
    have := card_le_card_sdiff_add_card (s := S) (t := {j, k})
    omega
  rcases (show S.card = 2 ∨ S.card = 3 by omega) with c | c
  · obtain ⟨a, b, ab, rfl⟩ := card_eq_two.1 c
    rw [sum_pair ab] at le
    have := (H.two _ c).2
    linarith [jS a (mem_insert_self _ _) b (mem_insert_of_mem (mem_singleton_self _)) ab]
  · have := H.three S c (by omega)
    have jk' : ({j, k} : Finset (Fin n)) ⊆ S := by
      by_contra h
      have c1 : (S \ {j, k}).card ≤ 1 := card_le_one.2 fun a ha b hb => by
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at ha hb
        exact one a ha.1 b hb.1 ha.2.1 ha.2.2 hb.2.1 hb.2.2
      have c2 : (S ∩ {j, k}).card ≤ 1 := by
        have : S ∩ {j, k} ⊂ {j, k} := Finset.ssubset_iff_subset_ne.2
          ⟨inter_subset_right, fun e => h (e ▸ inter_subset_left)⟩
        have := card_lt_card this
        have c2 : ({j, k} : Finset (Fin n)).card ≤ 2 := card_le_two
        omega
      have := card_sdiff_add_card_inter S {j, k}
      omega
    have rest : (S \ {j, k}).card = 1 := by
      rw [card_sdiff_of_subset jk', card_pair jk, c]
    obtain ⟨a, ha⟩ := card_eq_one.1 rest
    have am : a ∈ S \ {j, k} := by rw [ha]; exact mem_singleton_self a
    rw [mem_sdiff, mem_insert, mem_singleton, not_or] at am
    rw [← sum_sdiff jk', ha, sum_singleton, sum_pair jk, vo a (noti a am.1) am.2.1 am.2.2, vj,
      vk] at le
    linarith

/-- **Theorem A*(n)**, `n ≥ 5`. -/
theorem stable (hn : 5 ≤ n) (v : Finset (Fin n) → ℝ) (H : Near v) : IsStable v (A n) := by
  have hm := m4 hn
  have imp : ∀ x ∈ A n, x ∈ imputations v := fun x hx =>
    ⟨by rw [sum_of hx, H.all], fun i => by rw [H.one]; exact nonneg_of hn hx i⟩
  refine ⟨imp, fun y hy => ⟨fun yA ⟨x, hx, d⟩ => no_dom hn H hx yA d, fun no => ?_⟩⟩
  by_contra out
  apply no
  have y0 : ∀ i, 0 ≤ y i := fun i => by
    have := hy.2 i
    rwa [H.one] at this
  have ys : ∑ i, y i = m n ^ 2 := by rw [hy.1, H.all]
  have three : ∀ a b : Fin n, ∃ p q r : Fin n, p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧ r ≠ a ∧
      r ≠ b ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    intro a b
    have : 2 < ({a, b} : Finset (Fin n))ᶜ.card := by
      have c2 : ({a, b} : Finset (Fin n)).card ≤ 2 := card_le_two
      rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨p, hp, q, hq, r, hr, pq, pr, qr⟩ := two_lt_card.1 this
    rw [mem_compl, mem_insert, mem_singleton, not_or] at hp hq hr
    exact ⟨p, q, r, hp.1, hp.2, hq.1, hq.2, hr.1, hr.2, pq, pr, qr⟩
  have pair : ∀ x ∈ A n, ∀ a b : Fin n, a ≠ b → x a + x b = 2 * m n - 2 → y a < x a →
      y b < x b → ∃ x ∈ A n, Dominates v x y := by
    intro x xA a b ab s p q
    refine ⟨x, xA, {a, b}, insert_nonempty _ _, ?_, fun t ht => ?_⟩
    · rw [sum_pair ab, s]; exact (H.two _ (card_pair ab)).1
    · rcases mem_insert.1 ht with h | h
      · rw [h]; exact p
      · rw [mem_singleton.1 h]; exact q
  by_cases c1 : ∃ a b : Fin n, a ≠ b ∧ y a < m n - 1 ∧ y b < m n - 1
  · obtain ⟨a, b, ab, p, q⟩ := c1
    obtain ⟨i, j, k, ia, ib, ja, jb, ka, kb, ij, ik, jk⟩ := three a b
    have val : ∀ t, i ≠ t → j ≠ t → k ≠ t → Q i j k t = m n - 1 := fun t x y z => by
      unfold Q; rw [if_neg x.symm, if_neg (not_or.2 ⟨y.symm, z.symm⟩)]
    refine pair _ (Or.inr ⟨i, j, k, ij, ik, jk, rfl⟩) a b ab ?_ ?_ ?_
    · rw [val a ia ja ka, val b ib jb kb]; ring
    · rw [val a ia ja ka]; exact p
    · rw [val b ib jb kb]; exact q
  by_cases c2 : ∃ a b : Fin n, a ≠ b ∧ y a < m n - 2 ∧ y b < m n
  · obtain ⟨a, b, ab, p, q⟩ := c2
    obtain ⟨k, _, _, ka, kb, _⟩ := three a b
    have va : Q a b k a = m n - 2 := by unfold Q; rw [if_pos rfl]
    have vb : Q a b k b = m n := by unfold Q; rw [if_neg ab.symm, if_pos (Or.inl rfl)]
    refine pair _ (Or.inr ⟨a, b, k, ab, ka.symm, kb.symm, rfl⟩) a b ab ?_ ?_ ?_
    · rw [va, vb]; ring
    · rw [va]; exact p
    · rw [vb]; exact q
  by_cases c3 : ∃ i : Fin n, ∀ t, t ≠ i → y t < m n
  · obtain ⟨i, low⟩ := c3
    have card : (univ.erase i).card + 1 = n := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
    have val : ∀ t ∈ univ.erase i, P i t = m n := fun t ht => by
      unfold P; rw [if_neg (mem_erase.1 ht).1]
    refine ⟨P i, Or.inl ⟨i, rfl⟩, univ.erase i, card_pos.1 (by omega), ?_, fun t ht => ?_⟩
    · rw [sum_congr rfl val, sum_const, nsmul_eq_mul, H.co _ card]
      have : ((univ.erase i).card : ℝ) = m n := by
        have : ((univ.erase i).card : ℝ) + 1 = n := by exact_mod_cast card
        unfold m; linarith
      rw [this, sq]
    · rw [val t ht]; exact low t (mem_erase.1 ht).1
  exfalso
  apply out
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, -, min⟩ := exists_min_image univ y univ_nonempty
  -- two players with at least `m`, both different from the minimal one
  obtain ⟨j, ja, yj⟩ : ∃ j, j ≠ a ∧ m n ≤ y j := by
    by_contra h
    exact c3 ⟨a, fun t ta => not_le.1 fun k => h ⟨t, ta, k⟩⟩
  obtain ⟨k, kj, yk⟩ : ∃ k, k ≠ j ∧ m n ≤ y k := by
    by_contra h
    exact c3 ⟨j, fun t tj => not_le.1 fun k => h ⟨t, tj, k⟩⟩
  have notmin : ∀ t, t ≠ a → m n ≤ y t → ∀ s, m n ≤ y a → m n ≤ y s :=
    fun _ _ _ s h => h.trans (min s (mem_univ _))
  have ya : ¬ m n ≤ y a := fun h => by
    have : ∑ _t : Fin n, m n ≤ ∑ t, y t := sum_le_sum fun t _ => h.trans (min t (mem_univ _))
    rw [ys, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have e : (n : ℝ) = m n + 1 := by unfold m; ring
    rw [e] at this
    nlinarith
  have ka : k ≠ a := fun e => ya (e ▸ yk)
  by_cases low : y a < m n - 2
  · have big : ∀ t, P a t ≤ y t := fun t => by
      unfold P
      split_ifs with h
      · exact y0 t
      · by_contra c
        exact c2 ⟨a, t, Ne.symm h, low, not_le.1 c⟩
    have eq := (sum_eq_sum_iff_of_le (s := univ) fun t _ => big t).1 (by rw [sum_P, ys])
    have : y = P a := funext fun t => (eq t (mem_univ _)).symm
    exact this ▸ Or.inl ⟨a, rfl⟩
  · rw [not_lt] at low
    have others : ∀ t, t ≠ a → m n - 1 ≤ y t := fun t ta => by
      by_contra h
      rw [not_le] at h
      exact c1 ⟨a, t, ta.symm, (min t (mem_univ _)).trans_lt h, h⟩
    have big : ∀ t, Q a j k t ≤ y t := fun t => by
      unfold Q
      split_ifs with h h'
      · rw [h]; exact low
      · rcases h' with h' | h' <;> rw [h']
        exacts [yj, yk]
      · exact others t h
    have eq := (sum_eq_sum_iff_of_le (s := univ) fun t _ => big t).1
      (by rw [sum_Q ja.symm ka.symm kj.symm, ys])
    have : y = Q a j k := funext fun t => (eq t (mem_univ _)).symm
    exact this ▸ Or.inr ⟨a, j, k, ja.symm, ka.symm, kj.symm, rfl⟩

/-! ## Constant-sum games near the symmetric game -/

/-- Every constant-sum game whose middle coalitions are within `1/n` of the symmetric values
`|S| m² / n` has the stable set `A*(n)`. -/
theorem stable_near_symmetric (hn : 5 ≤ n) (v : Finset (Fin n) → ℝ) (cs : ConstantSum v)
    (one : ∀ i, v {i} = 0) (all : v univ = m n ^ 2)
    (near : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n →
      |v S - S.card * m n ^ 2 / n| < 1 / n) : IsStable v (A n) := by
  have hm := m4 hn
  have e : (n : ℝ) = m n + 1 := by unfold m; ring
  have n0 : (0 : ℝ) < n := by rw [e]; linarith
  have bounds : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n →
      S.card * m n ^ 2 - 1 < v S * n ∧ v S * n < S.card * m n ^ 2 + 1 := by
    intro S a b
    have h := abs_sub_lt_iff.1 (near S a b)
    have c : S.card * m n ^ 2 / n * n = S.card * m n ^ 2 := div_mul_cancel₀ _ n0.ne'
    have d : 1 / (n : ℝ) * n = 1 := div_mul_cancel₀ _ n0.ne'
    have h1 := mul_lt_mul_of_pos_right h.1 n0
    have h2 := mul_lt_mul_of_pos_right h.2 n0
    rw [sub_mul, c, d] at h1 h2
    constructor <;> linarith
  refine stable hn v ⟨one, all, fun S k => ?_, fun S k => ?_, fun S k k' => ?_, fun S k k' => ?_⟩
  · have c : Sᶜ.card = 1 := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨i, hi⟩ := card_eq_one.1 c
    have := cs S
    rw [all, hi, one, add_zero] at this
    exact this
  · have b := bounds S (by omega) (by omega)
    rw [k, e] at b
    push_cast at b
    constructor
    · have : (2 * m n - 2) * (m n + 1) ≤ v S * (m n + 1) := by nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    · have : v S * (m n + 1) < (2 * m n - 1) * (m n + 1) := by nlinarith
      exact lt_of_mul_lt_mul_right this (by linarith)
  · have b := bounds S (by omega) k'
    rw [k, e] at b
    push_cast at b
    have : v S * (m n + 1) < (3 * m n - 1) * (m n + 1) := by nlinarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  · have b := bounds S (by omega) k'
    rw [e] at b
    have s : (4 : ℝ) ≤ S.card := by exact_mod_cast k
    have : v S * (m n + 1) < (S.card * m n) * (m n + 1) := by
      nlinarith [mul_le_mul s hm (by norm_num : (0 : ℝ) ≤ 4) (by positivity)]
    exact lt_of_mul_lt_mul_right this (by linarith)

/-! ## The member: the symmetric game -/

noncomputable def member (n : ℕ) (S : Finset (Fin n)) : ℝ :=
  if S.card ≤ 1 then 0 else if S.card + 1 < n then S.card * m n ^ 2 / n else m n ^ 2

theorem member_stable (hn : 5 ≤ n) : ConstantSum (member n) ∧ IsStable (member n) (A n) := by
  have hm := m4 hn
  have n0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  have all : member n univ = m n ^ 2 := by
    unfold member
    rw [card_univ, Fintype.card_fin, if_neg (by omega), if_neg (by omega)]
  have cs : ConstantSum (member n) := by
    intro S
    have c : Sᶜ.card = n - S.card := by rw [card_compl, Fintype.card_fin]
    have le : S.card ≤ n := by simpa using card_le_univ S
    rw [all]
    unfold member
    rw [c]
    by_cases a : S.card ≤ 1
    · rw [if_pos a, if_neg (by omega), if_neg (by omega), zero_add]
    by_cases b : S.card + 1 < n
    · rw [if_neg a, if_pos b, if_neg (by omega), if_pos (by omega), Nat.cast_sub le]
      field_simp
      ring
    · rw [if_neg a, if_neg b, if_pos (by omega), add_zero]
  refine ⟨cs, stable_near_symmetric hn _ cs (fun i => ?_) all fun S a b => ?_⟩
  · unfold member; rw [card_singleton, if_pos le_rfl]
  · have e : member n S = S.card * m n ^ 2 / n := by
      unfold member; rw [if_neg (by omega), if_pos (by omega)]
    rw [e, sub_self, abs_zero]
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity

end VNM.AStarN

#print axioms VNM.AStarN.stable
#print axioms VNM.AStarN.stable_near_symmetric
#print axioms VNM.AStarN.member_stable
