import LargeNear

/-!
EXISTENCE-v43, section 22, Theorem U: `d` and `e` get `v {d,e} / 2` each.

Six players (any `N` with a four-element `T`), `v univ = 1`, constant sum, superadditive,
zero-normalised; `0 ≤ ε ≤ a/25`, `0 < a ≤ 1/10`, `2a + 5ε < b ≤ 1/2 - a - 2ε`; pairs within `ε` of
`a`; all triples at least `b - ε`; `v {d,e,t} ≥ 1 - b - ε` for every `t ∈ T` except one, `u`.
Then `{x_d = x_e = v{d,e}/2} × W` is stable for **every** stable set `W` of the reduced game, and
the reduced game has one (Theorem D).  The general criterion (Theorem 6) supplies everything but the
case of one underpaid outsider.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.TheoremU

open VNM.Product VNM.Joining

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N) (d e : N)

/-- Half of `v {d,e}` to each outsider. -/
noncomputable def pay : N → ℝ := fun i => if i = d ∨ i = e then v {d, e} / 2 else 0

structure Hyp (u : T) (a b ε : ℝ) : Prop where
  zero : ∀ i, v {i} = 0
  sa : Superadditive v
  cs : ConstantSum v
  one : v univ = 1
  de : d ≠ e
  hTc : Tᶜ = {d, e}
  four : T.card = 4
  ε0 : 0 ≤ ε
  ε25 : ε ≤ a / 25
  a0 : 0 < a
  a10 : a ≤ 1 / 10
  b1 : 2 * a + 5 * ε < b
  b2 : b ≤ 1 / 2 - a - 2 * ε
  pairs : ∀ i j : N, i ≠ j → a - ε ≤ v {i, j} ∧ v {i, j} ≤ a + ε
  triples : ∀ S : Finset N, S.card = 3 → b - ε ≤ v S
  strong : ∀ t : T, t ≠ u → 1 - b - ε ≤ v {d, e, t.1}

variable {v T d e} {u : T} {a b ε : ℝ}

/-- The capacity of `t`. -/
def cap (v : Finset N → ℝ) (T : Finset N) (d e : N) (t : T) : ℝ := 1 - v {d, e} - v (T.erase t.1)

namespace Hyp

variable (H : Hyp v T d e u a b ε)
include H

lemma cardT : Fintype.card T = 4 := by rw [Fintype.card_coe]; exact H.four

lemma pos (S : Finset N) : 0 ≤ v S := by
  have v0 : v ∅ = 0 := by
    have c := H.cs ∅
    rw [compl_empty] at c
    linarith
  induction S using Finset.induction with
  | empty => exact v0.ge
  | insert i S hi ih =>
    have := H.sa {i} S (by simpa using hi)
    rw [H.zero, ← insert_eq] at this
    linarith

lemma out (t : T) : t.1 ≠ d ∧ t.1 ≠ e := by
  have : t.1 ∉ Tᶜ := fun c => mem_compl.1 c t.2
  rw [H.hTc, mem_insert, mem_singleton, not_or] at this
  exact this

lemma co (t : T) : v (T.erase t.1) = 1 - v {d, e, t.1} := by
  have c : ({d, e, t.1} : Finset N)ᶜ = T.erase t.1 := by
    have m : ∀ i, i ∉ T ↔ i = d ∨ i = e := fun i => by
      rw [← mem_compl, H.hTc, mem_insert, mem_singleton]
    ext i
    have mi := m i
    rw [mem_compl, mem_insert, mem_insert, mem_singleton, mem_erase]
    constructor
    · intro h
      simp only [not_or] at h
      refine ⟨h.2.2, ?_⟩
      by_contra c
      rcases mi.1 c with x | x
      exacts [h.1 x, h.2.1 x]
    · rintro ⟨h1, h2⟩ (x | x | x)
      · exact mi.2 (Or.inl x) h2
      · exact mi.2 (Or.inr x) h2
      · exact h1 x
  have := H.cs {d, e, t.1}
  rw [c, H.one] at this
  linarith

lemma cap_eq (t : T) : cap v T d e t = v {d, e, t.1} - v {d, e} := by
  unfold cap; rw [H.co]; ring

lemma c3 (t : T) : ({d, e, t.1} : Finset N).card = 3 := by
  rw [card_insert_of_notMem (by simp [H.de, (H.out t).1.symm]), card_pair (H.out t).2.symm]

lemma cap_low (t : T) : b - a - 2 * ε ≤ cap v T d e t := by
  have := H.triples _ (H.c3 t)
  have := (H.pairs d e H.de).2
  rw [H.cap_eq]; linarith

lemma cap_high (t : T) (tu : t ≠ u) : 1 - b - a - 2 * ε ≤ cap v T d e t := by
  have := H.strong t tu
  have := (H.pairs d e H.de).2
  rw [H.cap_eq]; linarith

/-- A point of the core of the reduced game above `p`, equal to `p` on `F`. -/
lemma complete (p : T → ℝ) (p0 : ∀ t, 0 ≤ p t) (pc : ∀ t, p t ≤ cap v T d e t)
    (pp : ∀ s t : T, s ≠ t → v {s.1, t.1} ≤ p s + p t) (pt : ∑ t, p t ≤ 1 - v {d, e})
    (F : Finset T)
    (room : 1 - v {d, e} ≤ ∑ t, (if t ∈ F then p t else cap v T d e t)) :
    ∃ x : T → ℝ, (∀ t, p t ≤ x t ∧ x t ≤ cap v T d e t) ∧ (∀ t ∈ F, x t = p t) ∧
      ∑ t, x t = 1 - v {d, e} ∧ (∀ s t : T, s ≠ t → v {s.1, t.1} ≤ x s + x t) ∧
      (∀ t, 0 ≤ x t) := by
  obtain ⟨x, xb, xs⟩ := VNM.Large.fill univ p (fun t => if t ∈ F then p t else cap v T d e t)
    (fun t _ => by split_ifs; exacts [le_rfl, pc t]) _ pt room
  have lo : ∀ t, p t ≤ x t := fun t => (xb t (mem_univ _)).1
  refine ⟨x, fun t => ⟨lo t, ?_⟩, fun t tF => ?_, xs, fun s t st => ?_,
    fun t => (p0 t).trans (lo t)⟩
  · have := (xb t (mem_univ _)).2
    split_ifs at this
    exacts [this.trans (pc t), this]
  · have := (xb t (mem_univ _)).2
    rw [if_pos tF] at this
    exact le_antisymm this (lo t)
  · linarith [pp s t st, lo s, lo t]

end Hyp

/-- What one underpaid outsider `δ` needs. -/
def Beats (v : Finset N → ℝ) (T : Finset N) (d e δ : N) (z x : T → ℝ) : Prop :=
  (∑ t, x t = 1 - v {d, e}) ∧ (∀ t, 0 ≤ x t ∧ x t ≤ cap v T d e t) ∧
  (∀ s t : T, s ≠ t → v {s.1, t.1} ≤ x s + x t) ∧
  ∃ P : Finset T, P.Nonempty ∧ (∀ t ∈ P, z t < x t) ∧
    (∑ t ∈ P, x t ≤ v (P.map (Function.Embedding.subtype _)) ∨
      v {d, e} / 2 + ∑ t ∈ P, x t ≤ v (insert δ (P.map (Function.Embedding.subtype _))))

/-- The case of one underpaid outsider (the text's case (iii)). -/
lemma main (H : Hyp v T d e u a b ε) (δ δ' : N) (dd : ({δ, δ'} : Finset N) = {d, e})
    (ne : δ ≠ δ') (z : T → ℝ) (z0 : ∀ t, 0 ≤ z t) (zlo : 1 - v {d, e} < ∑ t, z t)
    (zhi : ∑ t, z t ≤ 1 - v {d, e} / 2) : ∃ x, Beats v T d e δ z x := by
  have four := H.cardT
  have ε0 := H.ε0
  have ε25 := H.ε25
  have a0 := H.a0
  have a10 := H.a10
  have b1 := H.b1
  have b2 := H.b2
  have cde := H.pairs d e H.de
  have mδ : δ = d ∨ δ = e := by
    have : δ ∈ ({d, e} : Finset N) := dd ▸ mem_insert_self _ _
    simpa using this
  have mδ' : δ' = d ∨ δ' = e := by
    have : δ' ∈ ({d, e} : Finset N) := dd ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa using this
  have δT : ∀ t : T, δ ≠ t.1 := fun t c => by
    rcases mδ with h | h
    exacts [(H.out t).1 (c ▸ h), (H.out t).2 (c ▸ h)]
  have δ'T : ∀ t : T, δ' ≠ t.1 := fun t c => by
    rcases mδ' with h | h
    exacts [(H.out t).1 (c ▸ h), (H.out t).2 (c ▸ h)]
  have pr : ∀ s t : T, s ≠ t → a - ε ≤ v {s.1, t.1} ∧ v {s.1, t.1} ≤ a + ε := fun s t st =>
    H.pairs _ _ fun c => st (Subtype.ext c)
  have capa : ∀ t, a + 3 * ε < cap v T d e t := fun t => by
    have := H.cap_low t
    linarith
  -- two players other than `u` hold at least one in capacity
  have two : ∀ s t : T, s ≠ u → t ≠ u → 1 ≤ cap v T d e s + cap v T d e t := fun s t su tu => by
    have := H.cap_high s su
    have := H.cap_high t tu
    linarith
  have sum4 : ∀ i j k l : T, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ∀ f : T → ℝ, ∑ t, f t = f i + f j + f k + f l := by
    intro i j k l ij ik il jk jl kl f
    have e' : (univ : Finset T) = {i, j, k, l} := by
      refine (eq_univ_of_card _ ?_).symm
      rw [card_insert_of_notMem (by simp [ij, ik, il]), card_insert_of_notMem (by simp [jk, jl]),
        card_pair kl, four]
    rw [e', sum_insert (by simp [ij, ik, il]), sum_insert (by simp [jk, jl]), sum_pair kl]
    ring
  have others : ∀ j k : T, j ≠ k → ∃ i l : T, i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧ i ≠ l := by
    intro j k jk
    have c : (univ \ {j, k} : Finset T).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, four, card_pair jk]
    obtain ⟨i, l, il, er⟩ := card_eq_two.1 c
    have mi : i ∈ (univ : Finset T) \ {j, k} := by rw [er]; simp
    have ml : l ∈ (univ : Finset T) \ {j, k} := by rw [er]; simp
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at mi ml
    exact ⟨i, l, mi.1, mi.2, ml.1, ml.2, il⟩
  have trip : ∀ j k : T, j ≠ k → b - ε ≤ v {δ, j.1, k.1} := fun j k jk => by
    refine H.triples _ ?_
    rw [card_insert_of_notMem (by simp [δT j, δT k]),
      card_pair fun c => jk (Subtype.ext c)]
  have vdj : ∀ j : T, a - ε ≤ v {δ, j.1} ∧ v {δ, j.1} ≤ a + ε := fun j => H.pairs _ _ (δT j)
  -- the pair step, used twice
  have pairStep : ∀ j k : T, j ≠ k → ∀ p : T → ℝ, (∀ t, 0 ≤ p t) → (∀ t, p t ≤ cap v T d e t) →
      z j < p j → z k < p k → p j + p k = b - a / 2 - 3 * ε / 2 →
      (∀ t, t ≠ j → t ≠ k → p t = a + ε) → ∃ x, Beats v T d e δ z x := by
    intro j k jk p p0 pc pj pk ps po
    obtain ⟨i, l, ij, ik, lj, lk, il⟩ := others j k jk
    have split := sum4 j k i l jk ij.symm lj.symm ik.symm lk.symm il
    have pi' := po i ij ik
    have pl := po l lj lk
    have pp : ∀ s t : T, s ≠ t → v {s.1, t.1} ≤ p s + p t := fun s t st => by
      have up := (pr s t st).2
      by_cases hs : s ≠ j ∧ s ≠ k
      · linarith [po s hs.1 hs.2, p0 t]
      by_cases ht : t ≠ j ∧ t ≠ k
      · linarith [po t ht.1 ht.2, p0 s]
      have es : s = j ∨ s = k := by
        by_contra c
        rw [not_or] at c
        exact hs c
      have et : t = j ∨ t = k := by
        by_contra c
        rw [not_or] at c
        exact ht c
      rcases es with e1 | e1 <;> rcases et with e2 | e2 <;> rw [e1, e2] at up ⊢ <;>
        first
          | exact absurd (e1.trans e2.symm) st
          | linarith
    have pt : ∑ t, p t ≤ 1 - v {d, e} := by
      rw [split, pi', pl]; linarith [cde.2]
    have room : 1 - v {d, e} ≤
        ∑ t, (if t ∈ ({j, k} : Finset T) then p t else cap v T d e t) := by
      rw [split, if_pos (by simp), if_pos (by simp), if_neg (by simp [ij, ik]),
        if_neg (by simp [lj, lk])]
      have both : 1 - 2 * a - 4 * ε ≤ cap v T d e i + cap v T d e l := by
        have li := H.cap_low i
        have ll := H.cap_low l
        by_cases iu : i = u
        · have := H.cap_high l fun c => il (iu.trans c.symm)
          linarith
        · have := H.cap_high i iu
          linarith
      linarith [cde.1]
    obtain ⟨x, xb, xF, xs, xp, x0⟩ := H.complete p p0 pc pp pt {j, k} room
    have xj := xF j (by simp)
    have xk := xF k (by simp)
    refine ⟨x, xs, fun t => ⟨x0 t, (xb t).2⟩, xp, {j, k}, insert_nonempty _ _, fun t ht => ?_,
      Or.inr ?_⟩
    · rcases mem_insert.1 ht with e' | ht
      · rw [e', xj]; exact pj
      · rw [mem_singleton.1 ht, xk]; exact pk
    · rw [sum_pair jk, map_insert, map_singleton, xj, xk, ps]
      have := trip j k jk
      show v {d, e} / 2 + (b - a / 2 - 3 * ε / 2) ≤ v {δ, j.1, k.1}
      linarith [cde.2]
  by_cases c1 : ∃ j : T, z j < v {δ, j.1} - v {d, e} / 2
  · -- step 1: one player
    obtain ⟨j, hj⟩ := c1
    set τ := v {δ, j.1} - v {d, e} / 2 with hτ
    have τ0 : 0 ≤ τ := by rw [hτ]; linarith [(vdj j).1, cde.2]
    have τa : τ ≤ a + ε := by rw [hτ]; linarith [(vdj j).2, cde.1]
    obtain ⟨p, hp⟩ : ∃ p : T → ℝ, ∀ t, p t = if t = j then τ else a + ε := ⟨_, fun _ => rfl⟩
    have pj : p j = τ := by rw [hp, if_pos rfl]
    have po : ∀ t, t ≠ j → p t = a + ε := fun t tj => by rw [hp, if_neg tj]
    have p0 : ∀ t, 0 ≤ p t := fun t => by
      rw [hp]; split_ifs; exacts [τ0, by linarith]
    have pa : ∀ t, p t ≤ a + ε := fun t => by
      rw [hp]; split_ifs; exacts [τa, le_rfl]
    have pc : ∀ t, p t ≤ cap v T d e t := fun t => (pa t).trans (by linarith [capa t])
    have pp : ∀ s t : T, s ≠ t → v {s.1, t.1} ≤ p s + p t := fun s t st => by
      have up := (pr s t st).2
      by_cases sj : s = j
      · have := po t (fun c => st (sj.trans c.symm))
        linarith [p0 s]
      · linarith [po s sj, p0 t]
    have pt : ∑ t, p t ≤ 1 - v {d, e} := by
      have := sum_le_sum (s := (univ : Finset T)) fun t _ => pa t
      rw [sum_const, card_univ, four, nsmul_eq_mul] at this
      push_cast at this
      linarith [cde.2]
    have room : 1 - v {d, e} ≤
        ∑ t, (if t ∈ ({j} : Finset T) then p t else cap v T d e t) := by
      -- two players other than `j` and `u`
      have : ∃ i l : T, i ≠ l ∧ i ≠ j ∧ l ≠ j ∧ i ≠ u ∧ l ≠ u := by
        by_cases ju : j = u
        · obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by rw [four]; decide) j
          obtain ⟨i, l, ij, ik, lj, lk, il⟩ := others j k hk.symm
          exact ⟨i, l, il, ij, lj, ju ▸ ij, ju ▸ lj⟩
        · obtain ⟨i, l, ij, iu, lj, lu, il⟩ := others j u ju
          exact ⟨i, l, il, ij, lj, iu, lu⟩
      obtain ⟨i, l, il, ij, lj, iu, lu⟩ := this
      have le : ∑ t ∈ ({i, l} : Finset T), cap v T d e t ≤
          ∑ t, (if t ∈ ({j} : Finset T) then p t else cap v T d e t) := by
        have e' : ∑ t ∈ ({i, l} : Finset T), cap v T d e t =
            ∑ t ∈ ({i, l} : Finset T),
              (if t ∈ ({j} : Finset T) then p t else cap v T d e t) := by
          refine sum_congr rfl fun t ht => ?_
          have : t ≠ j := by
            rcases mem_insert.1 ht with h | h
            · rw [h]; exact ij
            · rw [mem_singleton.1 h]; exact lj
          rw [if_neg (by simpa using this)]
        rw [e']
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => ?_
        split_ifs
        exacts [p0 t, by linarith [capa t]]
      rw [sum_pair il] at le
      linarith [two i l iu lu, H.pos {d, e}]
    obtain ⟨x, xb, xF, xs, xp, x0⟩ := H.complete p p0 pc pp pt {j} room
    have xj : x j = τ := by rw [xF j (mem_singleton_self _), pj]
    refine ⟨x, xs, fun t => ⟨x0 t, (xb t).2⟩, xp, {j}, singleton_nonempty _, fun t ht => ?_,
      Or.inr ?_⟩
    · rw [mem_singleton.1 ht, xj]; exact hj
    · rw [sum_singleton, map_singleton, xj, hτ]
      show v {d, e} / 2 + (v {δ, j.1} - v {d, e} / 2) ≤ v {δ, j.1}
      linarith
  have τz : ∀ j : T, v {δ, j.1} - v {d, e} / 2 ≤ z j := fun j =>
    not_lt.1 fun c => c1 ⟨j, c⟩
  by_cases c2 : ∃ j k : T, j ≠ k ∧ z j + z k < v {j.1, k.1}
  · -- step 2: a violated pair
    obtain ⟨j, k, jk, low, ku⟩ : ∃ j k : T, j ≠ k ∧ z j + z k < v {j.1, k.1} ∧ k ≠ u := by
      obtain ⟨j, k, jk, low⟩ := c2
      by_cases ku : k = u
      · refine ⟨k, j, jk.symm, ?_, fun c => jk (c.trans ku.symm)⟩
        rw [add_comm, pair_comm]; exact low
      · exact ⟨j, k, jk, low, ku⟩
    have zz : z j + z k < a + ε := lt_of_lt_of_le low (pr j k jk).2
    have zj := z0 j
    have zk := z0 k
    set η := b - a / 2 - 3 * ε / 2 with hη
    have ηa : a + ε ≤ η := by rw [hη]; linarith
    set γ := min ((η - z j - z k) / 2) (b - 2 * a - 3 * ε) with hγ
    have g0 : 0 < γ := lt_min (by linarith) (by linarith)
    have g1 : γ ≤ (η - z j - z k) / 2 := min_le_left _ _
    have g2 : γ ≤ b - 2 * a - 3 * ε := min_le_right _ _
    obtain ⟨p, hp⟩ : ∃ p : T → ℝ, ∀ t, p t =
        if t = j then z j + γ else if t = k then η - (z j + γ) else a + ε := ⟨_, fun _ => rfl⟩
    have pj : p j = z j + γ := by rw [hp, if_pos rfl]
    have pk : p k = η - (z j + γ) := by rw [hp, if_neg jk.symm, if_pos rfl]
    have po : ∀ t, t ≠ j → t ≠ k → p t = a + ε := fun t tj tk => by
      rw [hp, if_neg tj, if_neg tk]
    refine pairStep j k jk p (fun t => ?_) (fun t => ?_) (by rw [pj]; linarith)
      (by rw [pk]; linarith) (by rw [pj, pk]; ring) po
    · rw [hp]
      split_ifs
      exacts [by linarith, by linarith, by linarith]
    · rw [hp]
      split_ifs with h1 h2
      · rw [h1]
        have := H.cap_low j
        linarith
      · rw [h2]
        have := H.cap_high k ku
        have : η ≤ 1 - b - a - 2 * ε := by rw [hη]; linarith
        linarith
      · linarith [capa t]
  have pairs : ∀ j k : T, j ≠ k → v {j.1, k.1} ≤ z j + z k := fun j k jk =>
    not_lt.1 fun c => c2 ⟨j, k, jk, c⟩
  by_cases E : (univ.filter fun t => cap v T d e t ≤ z t).card ≤ 1
  · -- step 3: domination on a triple
    have ne' : Nonempty T := Fintype.card_pos_iff.1 (by rw [four]; decide)
    obtain ⟨t, rest, tl⟩ : ∃ t : T, (∀ j, j ≠ t → z j < cap v T d e j) ∧
        (cap v T d e t ≤ z t ∨ ∀ j, z j ≤ z t) := by
      by_cases c : ∃ t, cap v T d e t ≤ z t
      · obtain ⟨t, ht⟩ := c
        refine ⟨t, fun j jt => not_le.1 fun cj => jt ?_, Or.inl ht⟩
        exact card_le_one.1 E j (mem_filter.2 ⟨mem_univ _, cj⟩) t
          (mem_filter.2 ⟨mem_univ _, ht⟩)
      · rw [not_exists] at c
        obtain ⟨t, -, ht⟩ := exists_max_image univ z univ_nonempty
        exact ⟨t, fun j _ => not_le.1 (c j), Or.inr fun j => ht j (mem_univ _)⟩
    have c3' : ((univ : Finset T).erase t).card = 3 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, four]
    obtain ⟨i, j, k, ij, ik, jk, er⟩ := card_eq_three.1 c3'
    have ti : i ≠ t := (mem_erase.1 (er ▸ (by simp : i ∈ ({i, j, k} : Finset T)))).1
    have tj : j ≠ t := (mem_erase.1 (er ▸ (by simp : j ∈ ({i, j, k} : Finset T)))).1
    have tk : k ≠ t := (mem_erase.1 (er ▸ (by simp : k ∈ ({i, j, k} : Finset T)))).1
    have split := sum4 i j k t ij ik ti jk tj tk
    have memr : ∀ s : T, s ≠ t → s = i ∨ s = j ∨ s = k := fun s st => by
      have : s ∈ (univ : Finset T).erase t := mem_erase.2 ⟨st, mem_univ _⟩
      rwa [er, mem_insert, mem_insert, mem_singleton] at this
    have zs := zhi
    rw [split] at zs
    have big : a + 3 * ε < z t := by
      rcases tl with h | h
      · exact lt_of_lt_of_le (capa t) h
      · have zl := zlo
        rw [split] at zl
        linarith [h i, h j, h k, cde.2]
    have gi : 0 < cap v T d e i - z i := by linarith [rest i ti]
    have gj : 0 < cap v T d e j - z j := by linarith [rest j tj]
    have gk : 0 < cap v T d e k - z k := by linarith [rest k tk]
    obtain ⟨γ, g0, g1, gi', gj', gk'⟩ : ∃ γ : ℝ, 0 < γ ∧ 3 * γ ≤ z t - (a + 3 * ε) ∧
        z i + γ ≤ cap v T d e i ∧ z j + γ ≤ cap v T d e j ∧ z k + γ ≤ cap v T d e k := by
      refine ⟨min ((z t - (a + 3 * ε)) / 3)
        (min (cap v T d e i - z i) (min (cap v T d e j - z j) (cap v T d e k - z k))),
        ?_, ?_, ?_, ?_, ?_⟩
      · exact lt_min (by linarith) (lt_min gi (lt_min gj gk))
      · have := min_le_left ((z t - (a + 3 * ε)) / 3)
          (min (cap v T d e i - z i) (min (cap v T d e j - z j) (cap v T d e k - z k)))
        linarith
      · have := (min_le_right ((z t - (a + 3 * ε)) / 3) _).trans
          (min_le_left (cap v T d e i - z i)
            (min (cap v T d e j - z j) (cap v T d e k - z k)))
        linarith
      · have := (min_le_right ((z t - (a + 3 * ε)) / 3) _).trans
          ((min_le_right (cap v T d e i - z i) _).trans
            (min_le_left (cap v T d e j - z j) (cap v T d e k - z k)))
        linarith
      · have := (min_le_right ((z t - (a + 3 * ε)) / 3) _).trans
          ((min_le_right (cap v T d e i - z i) _).trans
            (min_le_right (cap v T d e j - z j) (cap v T d e k - z k)))
        linarith
    set X := 1 - v {d, e} - ((z i + γ) + (z j + γ) + (z k + γ)) with hX
    have Xlo : z t - v {d, e} / 2 - 3 * γ ≤ X := by rw [hX]; linarith
    set pt' := min (cap v T d e t) X with hpt
    have X0 : 0 ≤ X := by linarith [cde.2]
    have pt0 : 0 ≤ pt' := le_min (by linarith [capa t]) X0
    obtain ⟨p, hp⟩ : ∃ p : T → ℝ, ∀ s, p s = if s = t then pt' else z s + γ := ⟨_, fun _ => rfl⟩
    have pt_ : p t = pt' := by rw [hp, if_pos rfl]
    have po : ∀ s, s ≠ t → p s = z s + γ := fun s st => by rw [hp, if_neg st]
    have p0 : ∀ s, 0 ≤ p s := fun s => by
      rw [hp]; split_ifs; exacts [pt0, by linarith [z0 s]]
    have pc : ∀ s, p s ≤ cap v T d e s := fun s => by
      by_cases st : s = t
      · rw [st, pt_]; exact min_le_left _ _
      rw [po s st]
      rcases memr s st with h | h | h <;> rw [h] <;> assumption
    -- the pairs through `t`
    have tpair : ∀ s : T, s ≠ t → v {s.1, t.1} ≤ (z s + γ) + pt' := fun s st => by
      have up := (pr s t st).2
      rcases min_cases (cap v T d e t) X with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hpt, h]; linarith [capa t, z0 s]
      · rw [hpt, h]; linarith [τz s, (vdj s).1, cde.2]
    have pp : ∀ s s' : T, s ≠ s' → v {s.1, s'.1} ≤ p s + p s' := fun s s' ss => by
      by_cases h1 : s = t
      · have h2 : s' ≠ t := fun c => ss (h1.trans c.symm)
        rw [h1, pt_, po s' h2, pair_comm, add_comm]
        exact tpair s' h2
      by_cases h2 : s' = t
      · rw [h2, pt_, po s h1]; exact tpair s h1
      rw [po s h1, po s' h2]
      linarith [pairs s s' ss]
    have psum : ∑ s, p s ≤ 1 - v {d, e} := by
      rw [split, po i ti, po j tj, po k tk, pt_]
      linarith [min_le_right (cap v T d e t) X]
    have room : 1 - v {d, e} ≤ ∑ s, (if s ∈ ({t} : Finset T) then p s else cap v T d e s) := by
      rw [split, if_neg (by simpa using ti), if_neg (by simpa using tj),
        if_neg (by simpa using tk), if_pos (mem_singleton_self _), pt_]
      rcases min_cases (cap v T d e t) X with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hpt, h]
        -- the four capacities
        have key : ∀ s s' : T, s ≠ u → s' ≠ u → s ≠ s' →
            1 ≤ ∑ r, cap v T d e r := fun s s' su s'u ss => by
          have le : ∑ r ∈ ({s, s'} : Finset T), cap v T d e r ≤ ∑ r, cap v T d e r :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => by linarith [capa r]
          rw [sum_pair ss] at le
          exact (two s s' su s'u).trans le
        have one : 1 ≤ ∑ r, cap v T d e r := by
          by_cases iu : i = u
          · exact key j k (fun c => ij (iu.trans c.symm)) (fun c => ik (iu.trans c.symm)) jk
          by_cases ju : j = u
          · exact key i k iu (fun c => jk (ju.trans c.symm)) ik
          exact key i j iu ju ij
        rw [split] at one
        linarith [H.pos {d, e}]
      · rw [hpt, h, hX]; linarith
    obtain ⟨x, xb, xF, xs, xp, x0⟩ := H.complete p p0 pc pp psum {t} room
    have xt : x t = pt' := by rw [xF t (mem_singleton_self _), pt_]
    have zx : ∀ s, s ≠ t → z s < x s := fun s st => by
      have := (xb s).1
      rw [po s st] at this
      linarith
    refine ⟨x, xs, fun s => ⟨x0 s, (xb s).2⟩, xp, univ.erase t, card_pos.1 (by omega),
      fun s hs => zx s (mem_erase.1 hs).1, Or.inr ?_⟩
    rw [VNM.Large.erase_map]
    have td := H.out t
    have dT : d ∉ T := mem_compl.1 (by rw [H.hTc]; simp)
    have eT : e ∉ T := mem_compl.1 (by rw [H.hTc]; simp)
    have comp : (insert δ (T.erase t.1))ᶜ = {δ', t.1} := by
      have m : ∀ i, i ∉ T ↔ i = δ ∨ i = δ' := fun i => by
        rw [← mem_compl, H.hTc, ← dd, mem_insert, mem_singleton]
      ext r
      have mr := m r
      rw [mem_compl, mem_insert, mem_erase, mem_insert, mem_singleton]
      constructor
      · intro h
        rw [not_or] at h
        by_cases c : r = t.1
        · exact Or.inr c
        by_cases rT : r ∈ T
        · exact absurd ⟨c, rT⟩ h.2
        rcases mr.1 rT with x1 | x1
        · exact absurd x1 h.1
        · exact Or.inl x1
      · rintro (x1 | x1) (x2 | ⟨x2, x3⟩)
        · exact ne (x2.symm.trans x1)
        · exact mr.2 (Or.inr x1) x3
        · exact δT t (x2.symm.trans x1)
        · exact x2 x1
    have s := H.cs (insert δ (T.erase t.1))
    rw [comp, H.one] at s
    have dt := (H.pairs δ' t.1 (δ'T t)).2
    have sp := sum_erase_add univ x (mem_univ t)
    have key : v {δ', t.1} - v {d, e} / 2 ≤ x t := by
      rw [xt]
      rcases min_cases (cap v T d e t) X with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hpt, h]; linarith [capa t, H.pos {d, e}]
      · rw [hpt, h]; linarith [cde.2]
    linarith
  · -- step 4: two large coordinates
    obtain ⟨i, hi, k, hk, ik⟩ := one_lt_card.1 (not_le.1 E)
    replace hi := (mem_filter.1 hi).2
    replace hk := (mem_filter.1 hk).2
    obtain ⟨j, l, ji, jk, li, lk, jl⟩ := others i k ik
    have split := sum4 j l i k jl ji jk li lk ik
    have zs := zhi
    rw [split] at zs
    have zj := z0 j
    have zl := z0 l
    have cpos : 0 < v {d, e} := by linarith [cde.1]
    -- one of the two is `u`
    have hasu : i = u ∨ k = u := by
      by_contra c
      rw [not_or] at c
      linarith [two i k c.1 c.2]
    have ju : j ≠ u := fun c => by
      rcases hasu with h | h
      exacts [ji (c.trans h.symm), jk (c.trans h.symm)]
    have lu : l ≠ u := fun c => by
      rcases hasu with h | h
      exacts [li (c.trans h.symm), lk (c.trans h.symm)]
    set η := b - a / 2 - 3 * ε / 2 with hη
    have zjl : z j + z l < η := by
      have h1 : cap v T d e i + cap v T d e k ≥ 1 - 2 * v {d, e} - 3 * ε / 2 - 3 * a / 2 -
          3 * v {d, e} / 2 + 2 * v {d, e} - 2 * ε + 0 := by
        have ti := H.triples _ (H.c3 i)
        have tk := H.triples _ (H.c3 k)
        rw [H.cap_eq, H.cap_eq]
        rcases hasu with h | h
        · have := H.strong k fun c => ik (h.trans c.symm)
          linarith [cde.1, cde.2]
        · have := H.strong i fun c => ik (c.trans h.symm)
          linarith [cde.1, cde.2]
      have h2 : z j + z l ≤ 1 + 3 * v {d, e} / 2 - v {d, e, i.1} - v {d, e, k.1} := by
        rw [H.cap_eq] at hi hk
        linarith
      have ti := H.triples _ (H.c3 i)
      have tk := H.triples _ (H.c3 k)
      have : 1 - 2 * ε ≤ v {d, e, i.1} + v {d, e, k.1} := by
        rcases hasu with h | h
        · have := H.strong k fun c => ik (h.trans c.symm)
          linarith
        · have := H.strong i fun c => ik (c.trans h.symm)
          linarith
      rw [hη]
      linarith [cde.2]
    set s := (η - z j - z l) / 2 with hs
    have s0 : 0 < s := by rw [hs]; linarith
    obtain ⟨p, hp⟩ : ∃ p : T → ℝ, ∀ t, p t =
        if t = j then z j + s else if t = l then z l + s else a + ε := ⟨_, fun _ => rfl⟩
    have pj : p j = z j + s := by rw [hp, if_pos rfl]
    have pl : p l = z l + s := by rw [hp, if_neg jl.symm, if_pos rfl]
    have po : ∀ t, t ≠ j → t ≠ l → p t = a + ε := fun t tj tl => by
      rw [hp, if_neg tj, if_neg tl]
    have ηK : η ≤ 1 - b - a - 2 * ε := by rw [hη]; linarith
    refine pairStep j l jl p (fun t => ?_) (fun t => ?_) (by rw [pj]; linarith)
      (by rw [pl]; linarith) (by rw [pj, pl, hs]; ring) po
    · rw [hp]
      split_ifs
      exacts [by linarith, by linarith, by linarith]
    · rw [hp]
      split_ifs with h1 h2
      · rw [h1]
        have := H.cap_high j ju
        linarith
      · rw [h2]
        have := H.cap_high l lu
        linarith
      · linarith [capa t]

/-- **Theorem U**: the set is stable for every stable set of the reduced game. -/
theorem theoremU (H : Hyp v T d e u a b ε) (W : Set (T → ℝ))
    (hW : IsStable (sub v T (pay v d e)) W) : IsStable v (lifted T (pay v d e) W) := by
  have four := H.cardT
  have cde := H.pairs d e H.de
  have c0 : 0 < v {d, e} := by linarith [H.a0, H.ε25, cde.1]
  have dT : d ∉ T := mem_compl.1 (by rw [H.hTc]; simp)
  have eT : e ∉ T := mem_compl.1 (by rw [H.hTc]; simp)
  have payd : pay v d e d = v {d, e} / 2 := by unfold pay; rw [if_pos (Or.inl rfl)]
  have paye : pay v d e e = v {d, e} / 2 := by unfold pay; rw [if_pos (Or.inr rfl)]
  have qv : q v T (pay v d e) = 1 - v {d, e} := by
    unfold q
    rw [H.one, H.hTc, sum_pair H.de, payd, paye]; ring
  have vT : v T = 1 - v {d, e} := by
    have s := H.cs T
    rw [H.hTc, H.one] at s
    linarith
  have ne : T.Nonempty := card_pos.1 (by rw [H.four]; decide)
  have dle : v {d, e} ≤ 1 := by
    have := H.cs {d, e}
    rw [H.one] at this
    linarith [H.pos ({d, e} : Finset N)ᶜ]
  refine (criterion v T (pay v d e) H.zero ne (fun i _ => ?_) (by rw [qv]; linarith)
    (by rw [qv, vT]) W hW.1).2 ⟨hW, ?_⟩
  · unfold pay; split_ifs <;> linarith
  intro U hU sub' _ z z0 lo hi
  have subP : ∀ P : Finset T, P ≠ univ → sub v T (pay v d e) P =
      v (P.map (Function.Embedding.subtype _)) := fun P hP => by
    unfold VNM.Product.sub restrict; rw [if_neg hP]
  have subU : sub v T (pay v d e) univ = 1 - v {d, e} := by
    unfold VNM.Product.sub; rw [if_pos rfl, qv]
  have mapT : (univ : Finset T).map (Function.Embedding.subtype _) = T := by ext i; simp
  have subv : ∀ P : Finset T, sub v T (pay v d e) P =
      v (P.map (Function.Embedding.subtype _)) := fun P => by
    by_cases h : P = univ
    · rw [h, subU, mapT, vT]
    · exact subP P h
  rw [qv] at lo hi
  rw [H.hTc] at sub'
  by_cases both : d ∈ U ∧ e ∈ U
  · -- both outsiders underpaid: `{d,e}` itself
    obtain ⟨x, xW⟩ : W.Nonempty := by
      refine Set.nonempty_iff_ne_empty.2 fun c => ?_
      have nu : Nonempty T := ne.to_subtype
      have n4 : (0 : ℝ) < Fintype.card T := by rw [four]; norm_num
      have imp : (fun _ : T => (1 - v {d, e}) / Fintype.card T) ∈
          imputations (sub v T (pay v d e)) := by
        refine ⟨?_, fun i => ?_⟩
        · rw [subU, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ n4.ne']
        · rw [subP _ (fun c => by
            have := congrArg card c
            rw [card_singleton, card_univ, four] at this
            exact absurd this (by decide)), map_singleton, H.zero]
          exact div_nonneg (by linarith) n4.le
      obtain ⟨y, yW, -⟩ := hW.external imp (by rw [c]; exact Set.notMem_empty _)
      rw [c] at yW
      exact yW
    refine ⟨x, xW, {d, e}, fun i hi => ?_, ∅, Or.inl (insert_nonempty _ _), ?_,
      fun i hi => absurd hi (notMem_empty _)⟩
    · rcases mem_insert.1 hi with h | h
      · rw [h]; exact both.1
      · rw [mem_singleton.1 h]; exact both.2
    · rw [sum_pair H.de, payd, paye, sum_empty, map_empty, union_empty]
      linarith
  obtain ⟨δ, δ', dU, dd, nd, pδ, only⟩ : ∃ δ δ' : N, δ ∈ U ∧ ({δ, δ'} : Finset N) = {d, e} ∧
      δ ≠ δ' ∧ pay v d e δ = v {d, e} / 2 ∧ ∑ i ∈ U, pay v d e i = v {d, e} / 2 := by
    obtain ⟨i, im⟩ := hU
    have mi : i = d ∨ i = e := by simpa using sub' im
    have single : U = {i} := by
      refine eq_singleton_iff_unique_mem.2 ⟨im, fun j hj => ?_⟩
      have mj : j = d ∨ j = e := by simpa using sub' hj
      rcases mi with h | h <;> rcases mj with h' | h'
      · rw [h, h']
      · exact absurd ⟨h ▸ im, h' ▸ hj⟩ both
      · exact absurd ⟨h' ▸ hj, h ▸ im⟩ both
      · rw [h, h']
    rcases mi with h | h
    · subst h
      exact ⟨i, e, im, rfl, H.de, payd, by rw [single, sum_singleton, payd]⟩
    · subst h
      exact ⟨i, d, im, pair_comm _ _, H.de.symm, paye, by rw [single, sum_singleton, paye]⟩
  obtain ⟨x, xs, xb, xp, P, Pne, zx, le⟩ := main H δ δ' dd nd z z0 lo (by rw [only] at hi; linarith)
  -- `x` is in the core of the reduced game, hence in `W`
  have core : ∀ S : Finset T, sub v T (pay v d e) S ≤ ∑ i ∈ S, x i := by
    intro S
    have le4 : S.card ≤ 4 := by rw [← four]; exact card_le_univ S
    obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨_, rfl⟩
    have n4 : n ≤ 4 := hn ▸ le4
    interval_cases n
    · rw [card_eq_zero.1 hn, sum_empty, subv, map_empty]
      have s := H.cs ∅
      rw [compl_empty] at s
      linarith
    · obtain ⟨i, e'⟩ := card_eq_one.1 hn
      rw [e', sum_singleton, subv, map_singleton, H.zero]
      exact (xb i).1
    · obtain ⟨i, j, ij, e'⟩ := card_eq_two.1 hn
      rw [e', sum_pair ij, subv, map_insert, map_singleton]
      exact xp i j ij
    · have c1 : Sᶜ.card = 1 := by rw [card_compl, four, hn]
      obtain ⟨r, er⟩ := card_eq_one.1 c1
      have e' : S = univ.erase r := by rw [← compl_compl S, er, ← compl_singleton]
      have sp := sum_erase_add univ x (mem_univ r)
      have := (xb r).2
      unfold cap at this
      rw [e', subv, VNM.Large.erase_map]
      linarith
    · have e' : S = univ := eq_univ_of_card _ (by rw [hn, four])
      rw [e', subU, xs]
  have xW : x ∈ W := by
    by_contra out
    have xI : x ∈ imputations (sub v T (pay v d e)) := by
      refine ⟨by rw [subU, xs], fun i => ?_⟩
      rw [subv, map_singleton, H.zero]; exact (xb i).1
    obtain ⟨y, -, S, Sne, le', lt⟩ := hW.external xI out
    have := sum_lt_sum_of_nonempty Sne lt
    linarith [core S]
  rcases le with le | le
  · refine ⟨x, xW, ∅, empty_subset _, P, Or.inr Pne, ?_, zx⟩
    rw [sum_empty, zero_add, empty_union]
    exact le
  · refine ⟨x, xW, {δ}, singleton_subset_iff.2 dU, P, Or.inr Pne, ?_, zx⟩
    rw [sum_singleton, pδ, ← insert_eq]
    exact le

/-- The reduced game has a stable set, so `v` is solvable. -/
theorem solvable (H : Hyp v T d e u a b ε) : Solvable v := by
  have four := H.cardT
  have dT : d ∉ T := mem_compl.1 (by rw [H.hTc]; simp)
  have qv : q v T (pay v d e) = 1 - v {d, e} := by
    have payd : pay v d e d = v {d, e} / 2 := by unfold pay; rw [if_pos (Or.inl rfl)]
    have paye : pay v d e e = v {d, e} / 2 := by unfold pay; rw [if_pos (Or.inr rfl)]
    unfold q
    rw [H.one, H.hTc, sum_pair H.de, payd, paye]; ring
  have subU : sub v T (pay v d e) univ = 1 - v {d, e} := by
    unfold sub; rw [if_pos rfl, qv]
  have subP : ∀ P : Finset T, P ≠ univ → sub v T (pay v d e) P =
      v (P.map (Function.Embedding.subtype _)) := fun P hP => by
    unfold VNM.Product.sub restrict; rw [if_neg hP]
  have nu : ∀ P : Finset T, P.card < 4 → P ≠ univ := fun P hP c => by
    rw [c, card_univ, four] at hP; omega
  have img1 : ∀ i : T, sub v T (pay v d e) {i} = 0 := fun i => by
    rw [subP _ (nu _ (by simp)), map_singleton]
    exact H.zero _
  have img2 : ∀ i j : T, sub v T (pay v d e) {i, j} = v {i.1, j.1} := fun i j => by
    rw [subP _ (nu _ (card_le_two.trans_lt (by decide))), map_insert, map_singleton]
    rfl
  have img3 : ∀ r : T, sub v T (pay v d e) (univ.erase r) = v (T.erase r.1) := fun r => by
    rw [subP _ (nu _ (by rw [card_erase_of_mem (mem_univ _), card_univ, four]; decide)),
      VNM.Large.erase_map]
  have D : VNM.FourD.Hyp (sub v T (pay v d e)) := by
    refine ⟨img1, fun i j _ => ?_, fun i j r ij ri rj => ?_, fun i j ij => ?_⟩
    · rw [img2]; exact H.pos _
    · rw [img2, img3]
      have s : ({i.1, j.1} : Finset N) ⊆ T.erase r.1 := by
        intro t ht
        rcases mem_insert.1 ht with h | ht
        · rw [h]; exact mem_erase.2 ⟨fun c => ri (Subtype.ext c.symm), i.2⟩
        · rw [mem_singleton.1 ht]; exact mem_erase.2 ⟨fun c => rj (Subtype.ext c.symm), j.2⟩
      have := H.sa {i.1, j.1} (T.erase r.1 \ {i.1, j.1}) disjoint_sdiff
      rw [union_sdiff_of_subset s] at this
      linarith [H.pos (T.erase r.1 \ {i.1, j.1})]
    · unfold VNM.FourD.m
      rw [img2, img3, subU]
      have := H.cap_low i
      unfold cap at this
      have := (H.pairs i.1 j.1 fun c => ij (Subtype.ext c)).2
      linarith [H.b1, H.ε0]
  obtain ⟨W, hW⟩ : Solvable (sub v T (pay v d e)) := four_solvable _ four (Or.inl D)
  exact ⟨_, theoremU H W hW⟩

end VNM.TheoremU

#print axioms VNM.TheoremU.theoremU
#print axioms VNM.TheoremU.solvable
