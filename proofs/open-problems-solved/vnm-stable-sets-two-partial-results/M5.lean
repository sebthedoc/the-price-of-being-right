import StableSets
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! Theorem M5: core plus segments for five players. -/

open Finset

namespace VNM.M5

variable {v : Finset (Fin 5) → ℝ}

/-- worth of a pair -/
def w (v : Finset (Fin 5) → ℝ) (a b : Fin 5) : ℝ := v {a, b}
/-- the cap of player `i`: `1 - v(N - i)` -/
def m (v : Finset (Fin 5) → ℝ) (i : Fin 5) : ℝ := 1 - v (univ.erase i)
noncomputable def f (v : Finset (Fin 5) → ℝ) (k : Fin 5) : ℝ := (∑ j ∈ univ.erase k, w v k j - 1) / 3
noncomputable def p (v : Finset (Fin 5) → ℝ) (k : Fin 5) : ℝ := max (f v k) 0

structure Hyp (v : Finset (Fin 5) → ℝ) : Prop where
  sa : Superadditive v
  zero : ZeroNormalised v
  one : v univ = 1
  h1 : ∀ a b, a ≠ b → w v a b ≤ m v a + p v b
  h2 : ∀ a b i j k : Fin 5, [a, b, i, j, k].Nodup → 1 - w v a b ≤ m v i + m v j + m v k
  h3 : ∀ a b i j k : Fin 5, [a, b, i, j, k].Nodup → w v j k + w v a i + w v a b ≤ 1 + p v a
  h4 : ∀ a b i j k : Fin 5, [a, b, i, j, k].Nodup → f v a < 0 → f v b < 0 →
    w v i j + w v i k + w v j k ≤ 2 * (1 - w v a b)
  h5 : ∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ (w v a b + w v a c + w v b c) / 2
  h6 : ∀ k j, k ≠ j → 0 < f v k → f v k ≤ w v k j
  h7 : ∀ a b i j k : Fin 5, [a, b, i, j, k].Nodup →
    1 - (w v i j + w v i k + w v j k) / 2 ≤ m v a + m v b

/-- the segment of player `k` with partner `q` -/
def Seg (v : Finset (Fin 5) → ℝ) (k q : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ f v k ∧ x k = f v k - t ∧ x q = w v k q - f v k + t ∧
    ∀ j, j ≠ k → j ≠ q → x j = w v k j - f v k}

/-- core plus segments, one segment for every `k` with `f k > 0` -/
def W (v : Finset (Fin 5) → ℝ) (s : Fin 5 → Fin 5) : Set (Fin 5 → ℝ) :=
  core v ∪ {x | ∃ k, 0 < f v k ∧ x ∈ Seg v k (s k)}

/-! ### sums over five named players -/

lemma sum5 {a b c d e : Fin 5} (h : [a, b, c, d, e].Nodup) (g : Fin 5 → ℝ) :
    ∑ i, g i = g a + g b + g c + g d + g e := by
  have hu : [a, b, c, d, e].toFinset = univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup h]; rfl
  rw [← hu, List.sum_toFinset g h]
  simp [add_assoc]

lemma three_more : ∀ a b : Fin 5, a ≠ b → ∃ c d e : Fin 5, [a, b, c, d, e].Nodup := by decide
lemma two_more : ∀ a b c : Fin 5, [a, b, c].Nodup → ∃ d e : Fin 5, [a, b, c, d, e].Nodup := by
  decide
lemma four_more : ∀ a : Fin 5, ∃ b c d e : Fin 5, [a, b, c, d, e].Nodup := by decide

lemma ws (a b : Fin 5) : w v a b = w v b a := by unfold w; rw [pair_comm]

lemma f3 {k a b c d : Fin 5} (h : [k, a, b, c, d].Nodup) :
    3 * f v k + 1 = w v k a + w v k b + w v k c + w v k d := by
  have h1 : ∑ j ∈ univ.erase k, w v k j = w v k a + w v k b + w v k c + w v k d := by
    have h2 := sum5 h (fun j => if j = k then 0 else w v k j)
    have h3 : ∑ j ∈ univ.erase k, w v k j = ∑ j, (if j = k then 0 else w v k j) := by
      rw [← Finset.sum_erase (a := k) univ (f := fun j => if j = k then 0 else w v k j) (by simp)]
      exact Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_erase.1 hj).1])
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    obtain ⟨⟨ka, kb, kc, kd, -⟩, -⟩ := h
    rw [h3, h2]; simp [(Ne.symm ka), (Ne.symm kb), (Ne.symm kc), (Ne.symm kd)]
  unfold f; rw [h1]; ring

/-! ### monotonicity -/

lemma nonneg (H : Hyp v) {S : Finset (Fin 5)} (hS : S.Nonempty) : 0 ≤ v S := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => rw [H.zero]
  | cons a s ha hs ih =>
    have := H.sa {a} s (by simpa using ha)
    rw [H.zero a] at this
    rw [Finset.cons_eq_insert, Finset.insert_eq]; linarith

lemma mono (H : Hyp v) {S T : Finset (Fin 5)} (hS : S.Nonempty) (h : S ⊆ T) : v S ≤ v T := by
  rcases (T \ S).eq_empty_or_nonempty with h0 | h0
  · have : T = S := Subset.antisymm (sdiff_eq_empty_iff_subset.1 h0) h
    rw [this]
  · have h1 := H.sa S (T \ S) disjoint_sdiff
    rw [union_sdiff_of_subset h] at h1
    linarith [nonneg H h0]

lemma two_pairs (H : Hyp v) {a b c d : Fin 5} (h : [a, b, c, d].Nodup)
    {T : Finset (Fin 5)} (hT : ({a, b} ∪ {c, d} : Finset (Fin 5)) ⊆ T) :
    w v a b + w v c d ≤ v T := by
  have hd : Disjoint ({a, b} : Finset (Fin 5)) {c, d} := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    obtain ⟨⟨-, ac, ad, -⟩, ⟨bc, bd, -⟩, -⟩ := h
    simp [Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd]
  exact le_trans (H.sa _ _ hd) (mono H ⟨a, by simp⟩ hT)

lemma two_le (H : Hyp v) {a b c d : Fin 5} (h : [a, b, c, d].Nodup) : w v a b + w v c d ≤ 1 := by
  have := two_pairs H h (subset_univ _)
  rwa [H.one] at this

lemma w0 (H : Hyp v) (a b : Fin 5) : 0 ≤ w v a b := nonneg H ⟨a, by simp⟩

lemma m0 (H : Hyp v) (i : Fin 5) : 0 ≤ m v i := by
  have : v (univ.erase i) ≤ v univ := by
    have h : (univ.erase i : Finset (Fin 5)).Nonempty := by
      revert i; decide
    exact mono H h (subset_univ _)
  unfold m; rw [H.one] at this; linarith

lemma m1 (H : Hyp v) (i : Fin 5) : m v i ≤ 1 := by
  have h : (univ.erase i : Finset (Fin 5)).Nonempty := by
    revert i; decide
  unfold m; linarith [nonneg H h]

lemma fp (k : Fin 5) : f v k ≤ p v k := le_max_left _ _
lemma p_of {k : Fin 5} (h : 0 ≤ f v k) : p v k = f v k := max_eq_left h

/-! ### preliminaries -/

lemma H3f (H : Hyp v) {k i j a b : Fin 5} (h : [k, i, j, a, b].Nodup) (hf : 0 < f v k) :
    w v i j ≤ w v k i + w v k j - 2 * f v k := by
  have h' : [k, a, b, i, j].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢; tauto
  have h1 := H.h3 k a b i j h'
  rw [p_of hf.le, ws (v := v) k b] at h1
  have h2 := f3 (v := v) h
  rw [ws (v := v) k b] at h2
  linarith

lemma L0 (H : Hyp v) {h k : Fin 5} (hk : h ≠ k) : f v h + f v k ≤ w v h k := by
  obtain ⟨a, b, c, n⟩ := three_more h k hk
  have e1 := f3 (v := v) n
  have n2 : [k, h, a, b, c].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
  have e2 := f3 (v := v) n2
  rw [ws (v := v) k h] at e2
  have m2 := H.h2 h k a b c n
  have br : ∀ x y z : Fin 5, [h, x, k, y].Nodup → z ≠ h → z ≠ k → z ≠ x → z ≠ y →
      w v h x + w v k y ≤ 1 - m v z := by
    intro x y z hn z1 z2 z3 z4
    have : w v h x + w v k y ≤ v (univ.erase z) := by
      apply two_pairs H hn
      intro q hq
      simp only [mem_union, mem_insert, mem_singleton] at hq
      rw [mem_erase]; refine ⟨?_, mem_univ _⟩
      rcases hq with (rfl | rfl) | (rfl | rfl) <;> exact Ne.symm ‹_›
    unfold m; linarith
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at n
  obtain ⟨⟨-, ha, hb, hc⟩, ⟨ka, kb, kc⟩, ⟨ab, ac⟩, bc⟩ := n
  have q1 := br a b c (by simp [*, Ne.symm]) (Ne.symm hc) (Ne.symm kc) (Ne.symm ac) (Ne.symm bc)
  have q2 := br b c a (by simp [*, Ne.symm]) (Ne.symm ha) (Ne.symm ka) ab ac
  have q3 := br c a b (by simp [*, Ne.symm]) (Ne.symm hb) (Ne.symm kb) bc (Ne.symm ab)
  linarith

lemma L1 (H : Hyp v) (k : Fin 5) : f v k ≤ m v k := by
  by_contra hc
  rw [not_le] at hc
  have hf : 0 < f v k := lt_of_le_of_lt (m0 H k) hc
  obtain ⟨a, b, c, d, n⟩ := four_more k
  have e := f3 (v := v) n
  have key : ∀ j, j ≠ k → w v k j ≤ m v k := by
    intro j hj
    have h1 := H.h1 k j hj.symm
    by_cases hfj : 0 < f v j
    · rw [p_of hfj.le] at h1
      have := L0 H hj.symm
      linarith
    · have : p v j = 0 := max_eq_right (not_lt.1 hfj)
      linarith
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  obtain ⟨⟨ka, kb, kc, kd, -⟩, -⟩ := n
  have := key a (Ne.symm ka)
  have := key b (Ne.symm kb)
  have := key c (Ne.symm kc)
  have := key d (Ne.symm kd)
  have := m1 H k
  linarith

lemma L3T (H : Hyp v) {a b i j k : Fin 5} (n : [a, b, i, j, k].Nodup) :
    w v i j + w v i k + w v j k ≤ 2 * (1 - w v a b) := by
  have key : ∀ a b : Fin 5, [a, b, i, j, k].Nodup → 0 ≤ f v a →
      w v i j + w v i k + w v j k ≤ 2 * (1 - w v a b) := by
    intro a b n hf
    have n1 : [a, b, i, j, k].Nodup := n
    have n2 : [a, b, j, i, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have n3 : [a, b, k, i, j].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have q1 := H.h3 a b i j k n1
    have q2 := H.h3 a b j i k n2
    have q3 := H.h3 a b k i j n3
    rw [p_of hf] at q1 q2 q3
    have n4 : [a, i, j, k, b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have e := f3 (v := v) n4
    linarith
  by_cases ha : 0 ≤ f v a
  · exact key a b n ha
  by_cases hb : 0 ≤ f v b
  · have n' : [b, a, i, j, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    rw [ws (v := v) a b]; exact key b a n' hb
  exact H.h4 a b i j k n (not_le.1 ha) (not_le.1 hb)

lemma L3m (H : Hyp v) {a b : Fin 5} (ab : a ≠ b) : w v a b ≤ m v a + m v b := by
  obtain ⟨c, d, e, n⟩ := three_more a b ab
  have := L3T H n
  have := H.h7 a b c d e n
  linarith

/-! ### the core and the segments -/

lemma core_nn {x : Fin 5 → ℝ} (H : Hyp v) (hx : x ∈ core v) : ∀ i, 0 ≤ x i := by
  intro i; have := hx.1.2 i; rwa [H.zero] at this

lemma core_m (H : Hyp v) {x : Fin 5 → ℝ} (hx : x ∈ core v) (r : Fin 5) : x r ≤ m v r := by
  have h1 := hx.2 (univ.erase r)
  have h2 := Finset.sum_erase_add univ x (mem_univ r)
  rw [hx.1.1, H.one] at h2
  unfold m; linarith

lemma core_pair {x : Fin 5 → ℝ} (hx : x ∈ core v) {a b : Fin 5} (ab : a ≠ b) :
    w v a b ≤ x a + x b := by
  have := hx.2 {a, b}
  rwa [sum_pair ab] at this

lemma card_cases : ∀ S : Finset (Fin 5), S = ∅ ∨ (∃ a, S = {a}) ∨ (∃ a b, a ≠ b ∧ S = {a, b}) ∨
    (∃ a b c : Fin 5, [a, b, c].Nodup ∧ S = {a, b, c}) ∨ (∃ r, S = univ.erase r) ∨ S = univ := by
  decide

lemma sum3 {a b c : Fin 5} (n : [a, b, c].Nodup) (x : Fin 5 → ℝ) :
    ∑ i ∈ ({a, b, c} : Finset (Fin 5)), x i = x a + x b + x c := by
  have h : ({a, b, c} : Finset (Fin 5)) = [a, b, c].toFinset := by simp
  rw [h, List.sum_toFinset x n]; simp [add_assoc]

lemma mk_core (H : Hyp v) {x : Fin 5 → ℝ} (hs : ∑ i, x i = 1) (h0 : ∀ i, 0 ≤ x i)
    (hp : ∀ a b : Fin 5, a ≠ b → w v a b ≤ x a + x b) (hm : ∀ r, x r ≤ m v r) : x ∈ core v := by
  have he : v ∅ ≤ 0 := by
    have := H.sa ∅ ∅ (disjoint_empty_left _)
    rw [empty_union] at this; linarith
  refine ⟨⟨by rw [H.one]; exact hs, fun i => by rw [H.zero]; exact h0 i⟩, fun S => ?_⟩
  rcases card_cases S with rfl | ⟨a, rfl⟩ | ⟨a, b, ab, rfl⟩ | ⟨a, b, c, n, rfl⟩ | ⟨r, rfl⟩ | rfl
  · simpa using he
  · rw [H.zero, sum_singleton]; exact h0 a
  · rw [sum_pair ab]; exact hp a b ab
  · have h1 := H.h5 a b c n
    rw [sum3 n]
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨ab, ac, -⟩, ⟨bc, -⟩, -⟩ := n
    linarith [hp a b ab, hp a c ac, hp b c bc]
  · have h2 := Finset.sum_erase_add univ x (mem_univ r)
    have := hm r
    unfold m at this; linarith
  · rw [hs, H.one]

lemma seg_get {x : Fin 5 → ℝ} {k q a b c : Fin 5} (n : [k, q, a, b, c].Nodup)
    (hx : x ∈ Seg v k q) : ∃ t, 0 ≤ t ∧ t ≤ f v k ∧ x k = f v k - t ∧
      x q = w v k q - f v k + t ∧ x a = w v k a - f v k ∧ x b = w v k b - f v k ∧
      x c = w v k c - f v k := by
  obtain ⟨t, t0, t1, e1, e2, e3⟩ := hx
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  obtain ⟨⟨-, ka, kb, kc, -⟩, ⟨qa, qb, qc, -⟩, -⟩ := n
  exact ⟨t, t0, t1, e1, e2, e3 a (Ne.symm ka) (Ne.symm qa), e3 b (Ne.symm kb) (Ne.symm qb), e3 c (Ne.symm kc) (Ne.symm qc)⟩

/-- every other coordinate is at least `w k j - f k` -/
lemma seg_ge {x : Fin 5 → ℝ} {k q j : Fin 5} (hx : x ∈ Seg v k q) (hj : j ≠ k) :
    w v k j - f v k ≤ x j := by
  obtain ⟨t, t0, t1, e1, e2, e3⟩ := hx
  by_cases h : j = q
  · subst h; rw [e2]; linarith
  · rw [e3 j hj h]

lemma seg_k {x : Fin 5 → ℝ} {k q : Fin 5} (hx : x ∈ Seg v k q) : x k ≤ f v k := by
  obtain ⟨t, t0, t1, e1, e2, e3⟩ := hx; rw [e1]; linarith

lemma seg_imp (H : Hyp v) {x : Fin 5 → ℝ} {k q : Fin 5} (kq : k ≠ q) (hf : 0 < f v k)
    (hx : x ∈ Seg v k q) : x ∈ imputations v := by
  obtain ⟨a, b, c, n⟩ := three_more k q kq
  obtain ⟨t, t0, t1, e1, e2, e3, e4, e5⟩ := seg_get n hx
  refine ⟨?_, fun i => ?_⟩
  · rw [sum5 n x, H.one, e1, e2, e3, e4, e5]
    have := f3 (v := v) n
    linarith
  · rw [H.zero]
    by_cases hi : i = k
    · subst hi; rw [e1]; linarith
    · have := seg_ge hx hi
      have := H.h6 k i (Ne.symm hi) hf
      linarith

lemma seg_pair (H : Hyp v) {x : Fin 5 → ℝ} {k q i j : Fin 5} (hf : 0 < f v k)
    (hx : x ∈ Seg v k q) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : w v i j ≤ x i + x j := by
  have h3 : ∀ k i j : Fin 5, k ≠ i → k ≠ j → i ≠ j → ∃ a b : Fin 5, [k, i, j, a, b].Nodup := by
    decide
  obtain ⟨a, b, n⟩ := h3 k i j (Ne.symm ik) (Ne.symm jk) ij
  have := H3f H n hf
  have := seg_ge hx ik
  have := seg_ge hx jk
  linarith

lemma L2c (H : Hyp v) {x : Fin 5 → ℝ} (hx : x ∈ core v) (k : Fin 5) : f v k ≤ x k := by
  obtain ⟨a, b, c, d, n⟩ := four_more k
  have e := f3 (v := v) n
  have s := sum5 n x
  rw [hx.1.1, H.one] at s
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  obtain ⟨⟨ka, kb, kc, kd, -⟩, -⟩ := n
  linarith [core_pair hx ka, core_pair hx kb, core_pair hx kc, core_pair hx kd]

/-! ### internal stability -/

lemma sum_lt {x y : Fin 5 → ℝ} {S : Finset (Fin 5)} (hS : S.Nonempty)
    (h : ∀ i ∈ S, y i < x i) : ∑ i ∈ S, y i < ∑ i ∈ S, x i :=
  Finset.sum_lt_sum_of_nonempty hS h

theorem internal (H : Hyp v) (s : Fin 5 → Fin 5) (hs : ∀ k, 0 < f v k → s k ≠ k)
    {x y : Fin 5 → ℝ} (hx : x ∈ W v s) (hy : y ∈ W v s) : ¬ Dominates v x y := by
  rintro ⟨S, hS, hle, hgt⟩
  have hlt := sum_lt hS hgt
  rcases hy with hy | ⟨k, hf, hy⟩
  · exact absurd (lt_of_le_of_lt (hy.2 S) hlt) (not_lt.2 hle)
  have kq : k ≠ s k := (hs k hf).symm
  have xi : x ∈ imputations v := by
    rcases hx with hx | ⟨h, hfh, hx⟩
    · exact hx.1
    · exact seg_imp H (hs h hfh).symm hfh hx
  have yi : y ∈ imputations v := seg_imp H kq hf hy
  have x0 : ∀ i, 0 ≤ x i := fun i => by have := xi.2 i; rwa [H.zero] at this
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have two : ∀ i, S ≠ {i} := by
    intro i h
    rw [h, sum_singleton, H.zero] at hle
    have := hgt i (by rw [h]; simp)
    linarith [y0 i]
  -- `x` is not on the segment of `k`
  have hxk : x ∉ Seg v k (s k) := by
    intro hx'
    obtain ⟨t, -, -, e1, e2, e3⟩ := hx'
    obtain ⟨t', -, -, g1, g2, g3⟩ := hy
    have sub : ∀ i ∈ S, i = k ∨ i = s k := by
      intro i hi
      by_contra hc
      rw [not_or] at hc
      have := hgt i hi
      rw [e3 i hc.1 hc.2, g3 i hc.1 hc.2] at this
      exact lt_irrefl _ this
    have notboth : ¬ (k ∈ S ∧ s k ∈ S) := by
      rintro ⟨a, b⟩
      have h1 := hgt k a
      have h2 := hgt _ b
      rw [e1, g1] at h1
      rw [e2, g2] at h2
      linarith
    obtain ⟨i, hi⟩ := hS
    apply two i
    refine eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => ?_⟩
    rcases sub i hi with a | a <;> rcases sub j hj with b | b
    · rw [a, b]
    · exact absurd ⟨a ▸ hi, b ▸ hj⟩ notboth
    · exact absurd ⟨b ▸ hj, a ▸ hi⟩ notboth
    · rw [a, b]
  have L2 : f v k ≤ x k := by
    rcases hx with hx | ⟨h, hfh, hx⟩
    · exact L2c H hx k
    · have hk : h ≠ k := by
        rintro rfl; exact hxk hx
      have := seg_ge hx hk.symm
      have := L0 H hk
      linarith
  have yk : y k ≤ f v k := seg_k hy
  rcases card_cases S with rfl | ⟨a, rfl⟩ | ⟨a, b, ab, rfl⟩ | ⟨a, b, c, n, rfl⟩ | ⟨r, rfl⟩ | rfl
  · exact not_nonempty_empty hS
  · exact two a rfl
  · -- pairs
    have key : ∀ j, j ≠ k → w v k j ≤ v {k, j} → y k < x k → y j < x j →
        x k + x j ≤ v {k, j} → y k + y j < w v k j → False := by
      intro j jk _ g1 g2 g3 g4
      by_cases hj : j = s k
      · obtain ⟨t, -, -, e1, e2, -⟩ := hy
        rw [hj, e1, e2] at g4; linarith
      · obtain ⟨t, -, -, e1, -, e3⟩ := hy
        rw [e3 j jk hj] at g2
        unfold w at g2
        linarith
    have ga := hgt a (by simp)
    have gb := hgt b (by simp)
    simp only [sum_pair ab] at hle hlt
    by_cases ha : a = k
    · subst ha
      exact key b (Ne.symm ab) (le_refl _) ga gb hle (lt_of_lt_of_le hlt hle)
    by_cases hb : b = k
    · subst hb
      have e : ({a, b} : Finset (Fin 5)) = {b, a} := pair_comm a b
      rw [e] at hle
      have h1 : x b + x a ≤ v {b, a} := by linarith
      have h2 : y b + y a < w v b a := by unfold w; linarith
      exact key a ab (le_refl _) gb ga h1 h2
    have := seg_pair H hf hy ab ha hb
    unfold w at this; linarith
  · -- triples
    have h5 := H.h5 a b c n
    simp only [sum3 n] at hle hlt
    have ga := hgt a (by simp)
    have gb := hgt b (by simp)
    have gc := hgt c (by simp)
    have n' := n
    simp only [List.nodup_cons, List.mem_cons, not_or] at n'
    obtain ⟨⟨ab, ac, -⟩, ⟨bc, -⟩, -⟩ := n'
    by_cases hk : k = a ∨ k = b ∨ k = c
    · have key : ∀ i j : Fin 5, [k, i, j].Nodup → y i < x i → y j < x j →
          (w v k i + w v k j + w v i j) / 2 < x k + x i + x j := by
        intro i j n3 gi gj
        obtain ⟨d, e, n5⟩ := two_more k i j n3
        have h3 := H3f H n5 hf
        simp only [List.nodup_cons, List.mem_cons, not_or] at n3
        obtain ⟨⟨ki, kj, -⟩, -⟩ := n3
        have := seg_ge hy (Ne.symm ki)
        have := seg_ge hy (Ne.symm kj)
        linarith
      rcases hk with h | h | h
      · subst h
        have := key b c (by simp [*]) gb gc
        linarith
      · subst h
        have := key a c (by simp [*, Ne.symm ab]) ga gc
        rw [ws (v := v) k a] at this
        linarith
      · subst h
        have := key a b (by simp [*, Ne.symm ac, Ne.symm bc]) ga gb
        rw [ws (v := v) k a, ws (v := v) k b] at this
        linarith
    · rw [not_or, not_or] at hk
      obtain ⟨ka, kb, kc⟩ := hk
      have := seg_pair H hf hy ab (Ne.symm ka) (Ne.symm kb)
      have := seg_pair H hf hy ac (Ne.symm ka) (Ne.symm kc)
      have := seg_pair H hf hy bc (Ne.symm kb) (Ne.symm kc)
      linarith
  · -- four players
    have xr := Finset.sum_erase_add univ x (mem_univ r)
    have yr := Finset.sum_erase_add univ y (mem_univ r)
    rw [xi.1, H.one] at xr
    rw [yi.1, H.one] at yr
    have mr : v (univ.erase r) = 1 - m v r := by unfold m; ring
    have h1 : m v r ≤ x r := by linarith
    have h2 : x r < y r := by linarith
    have rk : r ≠ k := by
      rintro rfl
      linarith [L1 H r]
    have rq : r = s k := by
      by_contra rq
      obtain ⟨t, -, -, -, -, e3⟩ := hy
      rw [e3 r rk rq] at h2
      have := H.h1 r k rk
      rw [p_of hf.le, ws (v := v) r k] at this
      linarith
    obtain ⟨a, b, c, n⟩ := three_more k (s k) kq
    have n' := n
    simp only [List.nodup_cons, List.mem_cons, not_or] at n'
    obtain ⟨⟨-, ka, kb, kc, -⟩, ⟨qa, qb, qc, -⟩, -⟩ := n'
    have ga := hgt a (by simp [rq, (Ne.symm qa)])
    have gb := hgt b (by simp [rq, (Ne.symm qb)])
    have gc := hgt c (by simp [rq, (Ne.symm qc)])
    have sx := sum5 n x
    rw [xi.1, H.one, ← rq] at sx
    have := seg_ge hy (Ne.symm ka)
    have := seg_ge hy (Ne.symm kb)
    have := seg_ge hy (Ne.symm kc)
    have e := f3 (v := v) n
    rw [← rq] at e
    have h1' := H.h1 k r rk.symm
    rw [ws (v := v)] at h1'
    have := H.h1 r k rk
    rw [p_of hf.le, ws (v := v) r k] at this
    linarith
  · rw [xi.1, yi.1] at hlt
    exact lt_irrefl _ hlt

/-! ### external stability -/

lemma E1 (H : Hyp v) (s : Fin 5 → Fin 5) (hs : ∀ k, 0 < f v k → s k ≠ k)
    {y : Fin 5 → ℝ} (yi : y ∈ imputations v) (hy : y ∉ W v s) {k : Fin 5} (hk : y k < f v k) :
    ∃ x ∈ W v s, Dominates v x y := by
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have hf : 0 < f v k := lt_of_le_of_lt (y0 k) hk
  have kq : k ≠ s k := (hs k hf).symm
  obtain ⟨a, b, c, n⟩ := three_more k (s k) kq
  have n' := n
  simp only [List.nodup_cons, List.mem_cons, not_or] at n'
  obtain ⟨⟨-, ka, kb, kc, -⟩, ⟨qa, qb, qc, -⟩, -⟩ := n'
  -- points of the segment
  set pt : ℝ → Fin 5 → ℝ := fun t i =>
    if i = k then f v k - t else if i = s k then w v k (s k) - f v k + t else w v k i - f v k
    with hpt
  have mem : ∀ t, 0 ≤ t → t ≤ f v k → pt t ∈ W v s := by
    intro t t0 t1
    refine Or.inr ⟨k, hf, t, t0, t1, by simp [hpt], by simp [hpt, kq.symm], fun j j1 j2 => ?_⟩
    simp [hpt, j1, j2]
  have pk : ∀ t, pt t k = f v k - t := fun t => by simp [hpt]
  have pq : ∀ t, pt t (s k) = w v k (s k) - f v k + t := fun t => by simp [hpt, kq.symm]
  have po : ∀ t j, j ≠ k → j ≠ s k → pt t j = w v k j - f v k := fun t j j1 j2 => by
    simp [hpt, j1, j2]
  have pj0 : ∀ j, j ≠ k → pt 0 j = w v k j - f v k := by
    intro j j1
    by_cases h : j = s k
    · rw [h, pq]; ring
    · exact po 0 j j1 h
  by_cases hneg : ∃ j, j ≠ k ∧ y j < w v k j - f v k
  · obtain ⟨j, jk, hj⟩ := hneg
    refine ⟨pt 0, mem 0 (le_refl _) hf.le, {k, j}, ⟨k, by simp⟩, ?_, ?_⟩
    · rw [sum_pair (Ne.symm jk), pk, pj0 j jk]; unfold w; linarith
    · intro i hi
      rcases mem_insert.1 hi with h | h
      · rw [h, pk]; linarith
      · rw [mem_singleton.1 h, pj0 j jk]; exact hj
  have ge : ∀ j, j ≠ k → w v k j - f v k ≤ y j := fun j jk =>
    not_lt.1 (fun h => hneg ⟨j, jk, h⟩)
  have e := f3 (v := v) n
  have sy := sum5 n y
  rw [yi.1, H.one] at sy
  have ga := ge a (Ne.symm ka)
  have gb := ge b (Ne.symm kb)
  have gc := ge c (Ne.symm kc)
  have gq := ge (s k) kq.symm
  by_cases h0 : y a = w v k a - f v k ∧ y b = w v k b - f v k ∧ y c = w v k c - f v k
  · exfalso
    apply hy
    obtain ⟨h1, h2, h3⟩ := h0
    have : y = pt (f v k - y k) := by
      funext i
      have cases : ∀ k q a b c : Fin 5, [k, q, a, b, c].Nodup → ∀ i,
          i = k ∨ i = q ∨ i = a ∨ i = b ∨ i = c := by decide
      rcases cases k (s k) a b c n i with h | h | h | h | h <;> rw [h]
      · rw [pk]; ring
      · rw [pq]; linarith
      · rw [po _ a (Ne.symm ka) (Ne.symm qa), h1]
      · rw [po _ b (Ne.symm kb) (Ne.symm qb), h2]
      · rw [po _ c (Ne.symm kc) (Ne.symm qc), h3]
    rw [this]
    exact mem _ (by linarith) (by linarith [y0 k])
  have hq : y (s k) - (w v k (s k) - f v k) < f v k - y k := by
    by_contra hc
    exact h0 ⟨by linarith, by linarith, by linarith⟩
  set d := f v k - y k with hd
  set e' := y (s k) - (w v k (s k) - f v k) with he'
  have e0 : 0 ≤ e' := by linarith
  have dk : d ≤ f v k := by linarith [y0 k]
  set u := (e' + d) / 2 with hu
  refine ⟨pt u, mem u (by linarith) (by linarith), {k, s k}, ⟨k, by simp⟩, ?_, ?_⟩
  · rw [sum_pair kq, pk, pq]; unfold w; linarith
  · intro i hi
    rcases mem_insert.1 hi with h | h
    · rw [h, pk]; linarith
    · rw [mem_singleton.1 h, pq]; linarith

lemma E2 (H : Hyp v) (s : Fin 5 → Fin 5) {y : Fin 5 → ℝ} (yi : y ∈ imputations v)
    (hk : ∀ k, f v k ≤ y k) {a b : Fin 5} (ab : a ≠ b) (hv : y a + y b < w v a b) :
    ∃ x ∈ W v s, Dominates v x y := by
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have yp : ∀ k, p v k ≤ y k := fun k => max_le (hk k) (y0 k)
  have ya : y a < m v a := by linarith [H.h1 a b ab, yp b]
  have yb : y b < m v b := by
    have := H.h1 b a (Ne.symm ab)
    rw [ws (v := v) b a] at this
    linarith [yp a]
  have mm := L3m H ab
  set sl := w v a b - y a - y b with hsl
  set D := (m v a - y a) + (m v b - y b) with hD
  have D0 : 0 < D := by linarith
  set l := sl / D with hl
  have l0 : 0 < l := div_pos (by linarith) D0
  have l1 : l ≤ 1 := by rw [hl, div_le_one D0]; linarith
  have lD : l * D = sl := by rw [hl]; field_simp
  set xa := y a + l * (m v a - y a) with hxa
  set xb := y b + l * (m v b - y b) with hxb
  have sab : xa + xb = w v a b := by
    have : xa + xb = y a + y b + l * D := by rw [hxa, hxb, hD]; ring
    rw [this, lD, hsl]; ring
  have xa1 : y a < xa := by have := mul_pos l0 (sub_pos.2 ya); linarith
  have xb1 : y b < xb := by have := mul_pos l0 (sub_pos.2 yb); linarith
  have xa2 : xa ≤ m v a := by
    have := mul_le_of_le_one_left (sub_pos.2 ya).le l1; linarith
  have xb2 : xb ≤ m v b := by
    have := mul_le_of_le_one_left (sub_pos.2 yb).le l1; linarith
  have pa : p v a ≤ xa := le_trans (yp a) xa1.le
  have pb : p v b ≤ xb := le_trans (yp b) xb1.le
  obtain ⟨c, d, e, n⟩ := three_more a b ab
  have nn := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at nn
  obtain ⟨⟨-, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := nn
  have perm : ∀ a' b' c' d' e' : Fin 5, a' ≠ b' → a' ≠ c' → a' ≠ d' → a' ≠ e' → b' ≠ c' →
      b' ≠ d' → b' ≠ e' → c' ≠ d' → c' ≠ e' → d' ≠ e' → [a', b', c', d', e'].Nodup := by
    intros; simp [*]
  -- H3 with apex `a` or `b`
  have h3 : ∀ i j k g h : Fin 5, [i, j, k, g, h].Nodup →
      w v g h + w v i k + w v i j ≤ 1 + p v i := fun i j k g h n => H.h3 i j k g h n
  have pm : ∀ k, p v k ≤ m v k := fun k => max_le (L1 H k) (m0 H k)
  -- lower and upper bounds for `c`, `d`, `e`
  set Q := 1 - w v a b with hQ
  set Lc := max 0 (max (w v a c - xa) (w v b c - xb)) with hLc
  set Ld := max 0 (max (w v a d - xa) (w v b d - xb)) with hLd
  set Le := max 0 (max (w v a e - xa) (w v b e - xb)) with hLe
  set Uc := min (m v c) (Q - w v d e) with hUc
  set Ud := min (m v d) (Q - w v c e) with hUd
  set Ue := min (m v e) (Q - w v c d) with hUe
  have LU : ∀ k i j : Fin 5, [a, b, k, i, j].Nodup →
      max 0 (max (w v a k - xa) (w v b k - xb)) ≤ min (m v k) (Q - w v i j) := by
    intro k i j n5
    have h5 := n5
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at h5
    obtain ⟨⟨-, ak, ai, aj⟩, ⟨bk, bi, bj⟩, ⟨ki, kj⟩, ij⟩ := h5
    have q1 : w v a k ≤ m v k + p v a := by
      have := H.h1 k a (Ne.symm ak)
      rwa [ws (v := v) k a] at this
    have q2 : w v b k ≤ m v k + p v b := by
      have := H.h1 k b (Ne.symm bk)
      rwa [ws (v := v) k b] at this
    have q3 := h3 a b k i j n5
    have q4 := h3 b a k i j (perm _ _ _ _ _ (Ne.symm ab) bk bi bj ak ai aj ki kj ij)
    rw [ws (v := v) b a] at q4
    have q5 : w v a b + w v i j ≤ 1 := two_le H (by simp [*])
    apply le_min
    · exact max_le (m0 H k) (max_le (by linarith) (by linarith))
    · exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have LUc : Lc ≤ Uc := LU c d e n
  have LUd : Ld ≤ Ud := LU d c e (perm _ _ _ _ _ ab ad ac ae bd bc be (Ne.symm cd) de ce)
  have LUe : Le ≤ Ue := LU e c d (perm _ _ _ _ _ ab ae ac ad be bc bd (Ne.symm ce) (Ne.symm de) cd)
  -- the lower bounds fit
  have sL : Lc + Ld + Le ≤ Q := by
    have one : ∀ k i j : Fin 5, [a, b, k, i, j].Nodup →
        w v a k - xa ≤ Q ∧ w v b k - xb ≤ Q := by
      intro k i j n5
      have h5 := n5
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at h5
      obtain ⟨⟨-, ak, ai, aj⟩, ⟨bk, bi, bj⟩, ⟨ki, kj⟩, ij⟩ := h5
      have q3 := h3 a b k i j n5
      have q4 := h3 b a k i j (perm _ _ _ _ _ (Ne.symm ab) bk bi bj ak ai aj ki kj ij)
      rw [ws (v := v) b a] at q4
      have := w0 H i j
      constructor <;> linarith
    obtain ⟨oac, obc⟩ := one c d e n
    obtain ⟨oad, obd⟩ := one d c e (perm _ _ _ _ _ ab ad ac ae bd bc be (Ne.symm cd) de ce)
    obtain ⟨oae, obe⟩ := one e c d (perm _ _ _ _ _ ab ae ac ad be bc bd (Ne.symm ce) (Ne.symm de) cd)
    have two : ∀ i z : Fin 5, ∀ k l h : Fin 5, [i, z, k, l, h].Nodup →
        ∀ xi : ℝ, p v i ≤ xi → w v i k + w v i l + w v i z ≤ 1 + 2 * xi := by
      intro i z k l h n5 xi hxi
      have h5 := n5
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at h5
      obtain ⟨⟨iz, ik, il, ih⟩, ⟨zk, zl, zh⟩, ⟨kl, kh⟩, lh⟩ := h5
      have e := f3 (v := v) (k := i) (a := k) (b := l) (c := h) (d := z)
        (perm _ _ _ _ _ ik il ih iz kl kh (Ne.symm zk) lh (Ne.symm zl) (Ne.symm zh))
      have x1 : f v i ≤ xi := le_trans (le_max_left _ _) hxi
      have x2 : 0 ≤ xi := le_trans (le_max_right _ _) hxi
      have : 3 * f v i - w v i h ≤ 2 * xi := by
        by_cases hf : 0 < f v i
        · linarith [H.h6 i h ih hf]
        · linarith [w0 H i h]
      linarith
    have acd := two a b c d e n xa pa
    have ace := two a b c e d (perm _ _ _ _ _ ab ac ae ad bc be bd ce cd (Ne.symm de)) xa pa
    have ade := two a b d e c (perm _ _ _ _ _ ab ad ae ac bd be bc de (Ne.symm cd) (Ne.symm ce)) xa pa
    have bcd := two b a c d e (perm _ _ _ _ _ (Ne.symm ab) bc bd be ac ad ae cd ce de) xb pb
    have bce := two b a c e d (perm _ _ _ _ _ (Ne.symm ab) bc be bd ac ae ad ce cd (Ne.symm de)) xb pb
    have bde := two b a d e c (perm _ _ _ _ _ (Ne.symm ab) bd be bc ad ae ac de (Ne.symm cd) (Ne.symm ce)) xb pb
    rw [ws (v := v) b a] at bcd bce bde
    have allA : w v a c + w v a d + w v a e + w v a b ≤ 1 + 3 * xa := by
      have e1 := f3 (v := v) (k := a) (a := c) (b := d) (c := e) (d := b)
        (perm _ _ _ _ _ ac ad ae ab cd ce (Ne.symm bc) de (Ne.symm bd) (Ne.symm be))
      have : f v a ≤ xa := le_trans (le_max_left _ _) pa
      linarith
    have allB : w v b c + w v b d + w v b e + w v a b ≤ 1 + 3 * xb := by
      have e1 := f3 (v := v) (k := b) (a := c) (b := d) (c := e) (d := a)
        (perm _ _ _ _ _ bc bd be (Ne.symm ab) cd ce (Ne.symm ac) de (Ne.symm ad) (Ne.symm ae))
      rw [ws (v := v) b a] at e1
      have : f v b ≤ xb := le_trans (le_max_left _ _) pb
      linarith
    -- one bound from each side
    have m11 : ∀ k l : Fin 5, k ≠ l → a ≠ k → a ≠ l → b ≠ k → b ≠ l →
        w v a k + w v b l ≤ 1 := by
      intro k l kl ak al bk bl
      exact two_le H (by simp [*, Ne.symm])
    have r1 := m11 c d cd ac ad bc bd
    have r2 := m11 c e ce ac ae bc be
    have r3 := m11 d c (Ne.symm cd) ad ac bd bc
    have r4 := m11 d e de ad ae bd be
    have r5 := m11 e c (Ne.symm ce) ae ac be bc
    have r6 := m11 e d (Ne.symm de) ae ad be bd
    -- two bounds from one side, one from the other
    have t : ∀ i z k l h : Fin 5, [i, z, k, l, h].Nodup → ∀ xi : ℝ, p v i ≤ xi →
        w v i k + w v i l + w v z h ≤ 1 + xi := by
      intro i z k l h n5 xi hxi
      have h5 := n5
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at h5
      obtain ⟨⟨iz, ik, il, ih⟩, ⟨zk, zl, zh⟩, ⟨kl, kh⟩, lh⟩ := h5
      have := h3 i l k z h (perm _ _ _ _ _ il ik iz ih (Ne.symm kl) (Ne.symm zl) lh (Ne.symm zk) kh zh)
      linarith
    have s1 := t a b c d e n xa pa
    have s2 := t a b c e d (perm _ _ _ _ _ ab ac ae ad bc be bd ce cd (Ne.symm de)) xa pa
    have s3 := t a b d e c (perm _ _ _ _ _ ab ad ae ac bd be bc de (Ne.symm cd) (Ne.symm ce)) xa pa
    have s4 := t b a c d e (perm _ _ _ _ _ (Ne.symm ab) bc bd be ac ad ae cd ce de) xb pb
    have s5 := t b a c e d (perm _ _ _ _ _ (Ne.symm ab) bc be bd ac ae ad ce cd (Ne.symm de)) xb pb
    have s6 := t b a d e c (perm _ _ _ _ _ (Ne.symm ab) bd be bc ad ae ac de (Ne.symm cd) (Ne.symm ce)) xb pb
    have Q0 : 0 ≤ Q := by
      have := w0 H c d
      have q5 : w v a b + w v c d ≤ 1 := two_le H (by simp [*])
      linarith
    have mc : ∀ u1 u2 : ℝ, max 0 (max u1 u2) = 0 ∨ max 0 (max u1 u2) = u1 ∨
        max 0 (max u1 u2) = u2 := by
      intro u1 u2
      rcases max_choice 0 (max u1 u2) with h | h
      · exact Or.inl h
      · rcases max_choice u1 u2 with g | g
        · exact Or.inr (Or.inl (h.trans g))
        · exact Or.inr (Or.inr (h.trans g))
    rcases mc (w v a c - xa) (w v b c - xb) with h1 | h1 | h1 <;>
    rcases mc (w v a d - xa) (w v b d - xb) with h2 | h2 | h2 <;>
    rcases mc (w v a e - xa) (w v b e - xb) with h4 | h4 | h4 <;>
    (rw [hLc, hLd, hLe, h1, h2, h4]; linarith)
  -- the upper bounds are large enough
  have sU : Q ≤ Uc + Ud + Ue := by
    have q0 := H.h2 a b c d e n
    have t1 : w v d e ≤ m v d + m v e := L3m H de
    have t2 : w v c e ≤ m v c + m v e := L3m H ce
    have t3 : w v c d ≤ m v c + m v d := L3m H cd
    have u : ∀ k i j : Fin 5, [a, b, k, i, j].Nodup →
        w v j k + w v i k + w v a b ≤ 1 + m v k := by
      intro k i j n5
      have h5 := n5
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at h5
      obtain ⟨⟨-, ak, ai, aj⟩, ⟨bk, bi, bj⟩, ⟨ki, kj⟩, ij⟩ := h5
      have := h3 k j i a b (perm _ _ _ _ _ kj ki (Ne.symm ak) (Ne.symm bk) (Ne.symm ij) (Ne.symm aj) (Ne.symm bj)
        (Ne.symm ai) (Ne.symm bi) ab)
      rw [ws (v := v) k i, ws (v := v) k j] at this
      linarith [pm k]
    have u1 := u e c d (perm _ _ _ _ _ ab ae ac ad be bc bd (Ne.symm ce) (Ne.symm de) cd)
    have u2 := u d c e (perm _ _ _ _ _ ab ad ac ae bd bc be (Ne.symm cd) de ce)
    have u3 := u c d e n
    rw [ws (v := v) e d] at u2
    rw [ws (v := v) e c, ws (v := v) d c] at u3
    have T := L3T H n
    rcases min_choice (m v c) (Q - w v d e) with h1 | h1 <;>
    rcases min_choice (m v d) (Q - w v c e) with h2 | h2 <;>
    rcases min_choice (m v e) (Q - w v c d) with h4 | h4 <;>
    (rw [hUc, hUd, hUe, h1, h2, h4]; linarith)
  -- a point between the bounds
  obtain ⟨lm, lm0, lm1, hlm⟩ : ∃ lm : ℝ, 0 ≤ lm ∧ lm ≤ 1 ∧
      lm * ((Uc - Lc) + (Ud - Ld) + (Ue - Le)) = Q - (Lc + Ld + Le) := by
    by_cases h : (Uc - Lc) + (Ud - Ld) + (Ue - Le) = 0
    · exact ⟨0, le_refl _, zero_le_one, by rw [zero_mul]; linarith⟩
    · have h' : 0 < (Uc - Lc) + (Ud - Ld) + (Ue - Le) :=
        lt_of_le_of_ne (by linarith) (Ne.symm h)
      refine ⟨(Q - (Lc + Ld + Le)) / ((Uc - Lc) + (Ud - Ld) + (Ue - Le)),
        div_nonneg (by linarith) h'.le, ?_, by field_simp⟩
      rw [div_le_one h']; linarith
  have bnd : ∀ L U : ℝ, L ≤ U → L ≤ L + lm * (U - L) ∧ L + lm * (U - L) ≤ U := by
    intro L U h
    have h1 := mul_nonneg lm0 (sub_nonneg.2 h)
    have h2 := mul_le_of_le_one_left (sub_nonneg.2 h) lm1
    constructor <;> linarith
  set xc := Lc + lm * (Uc - Lc) with hxc
  set xd := Ld + lm * (Ud - Ld) with hxd
  set xe := Le + lm * (Ue - Le) with hxe
  have scde : xc + xd + xe = Q := by
    have : xc + xd + xe = (Lc + Ld + Le) + lm * ((Uc - Lc) + (Ud - Ld) + (Ue - Le)) := by
      rw [hxc, hxd, hxe]; ring
    rw [this, hlm]; ring
  obtain ⟨c1, c2⟩ := bnd _ _ LUc
  obtain ⟨d1, d2⟩ := bnd _ _ LUd
  obtain ⟨e1, e2⟩ := bnd _ _ LUe
  rw [← hxc] at c1 c2
  rw [← hxd] at d1 d2
  rw [← hxe] at e1 e2
  set x : Fin 5 → ℝ := fun i =>
    if i = a then xa else if i = b then xb else if i = c then xc else
      if i = d then xd else xe with hx
  have va : x a = xa := by simp [hx]
  have vb : x b = xb := by simp [hx, (Ne.symm ab)]
  have vc : x c = xc := by simp [hx, (Ne.symm ac), (Ne.symm bc)]
  have vd : x d = xd := by simp [hx, (Ne.symm ad), (Ne.symm bd), (Ne.symm cd)]
  have ve : x e = xe := by simp [hx, (Ne.symm ae), (Ne.symm be), (Ne.symm ce), (Ne.symm de)]
  have cases : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by
    have : ∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup → ∀ i,
        i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by decide
    exact this a b c d e n
  have nnL : ∀ u1 u2 : ℝ, 0 ≤ max 0 (max u1 u2) := fun _ _ => le_max_left _ _
  have geA : ∀ u1 u2 : ℝ, u1 ≤ max 0 (max u1 u2) := fun _ _ =>
    le_trans (le_max_left _ _) (le_max_right _ _)
  have geB : ∀ u1 u2 : ℝ, u2 ≤ max 0 (max u1 u2) := fun _ _ =>
    le_trans (le_max_right _ _) (le_max_right _ _)
  have c0 : 0 ≤ xc := le_trans (nnL _ _) c1
  have d0 : 0 ≤ xd := le_trans (nnL _ _) d1
  have e0 : 0 ≤ xe := le_trans (nnL _ _) e1
  have pac : w v a c ≤ xa + xc := by linarith [le_trans (geA _ _) c1]
  have pbc : w v b c ≤ xb + xc := by linarith [le_trans (geB _ _) c1]
  have pad : w v a d ≤ xa + xd := by linarith [le_trans (geA _ _) d1]
  have pbd : w v b d ≤ xb + xd := by linarith [le_trans (geB _ _) d1]
  have pae : w v a e ≤ xa + xe := by linarith [le_trans (geA _ _) e1]
  have pbe : w v b e ≤ xb + xe := by linarith [le_trans (geB _ _) e1]
  have pcd : w v c d ≤ xc + xd := by
    have := le_trans e2 (min_le_right _ _)
    linarith
  have pce : w v c e ≤ xc + xe := by
    have := le_trans d2 (min_le_right _ _)
    linarith
  have pde : w v d e ≤ xd + xe := by
    have := le_trans c2 (min_le_right _ _)
    linarith
  have xcore : x ∈ core v := by
    apply mk_core H
    · rw [sum5 n x, va, vb, vc, vd, ve]; linarith
    · intro i
      rcases cases i with h | h | h | h | h <;> rw [h]
      · rw [va]; linarith [y0 a]
      · rw [vb]; linarith [y0 b]
      · rw [vc]; exact c0
      · rw [vd]; exact d0
      · rw [ve]; exact e0
    · intro i j ij
      rcases cases i with h | h | h | h | h <;> rcases cases j with g | g | g | g | g <;>
        rw [h, g] at ij ⊢ <;> first
        | exact absurd rfl ij
        | (simp only [va, vb, vc, vd, ve]; linarith [ws (v := v) a b, ws (v := v) a c,
            ws (v := v) a d, ws (v := v) a e, ws (v := v) b c, ws (v := v) b d,
            ws (v := v) b e, ws (v := v) c d, ws (v := v) c e, ws (v := v) d e])
    · intro i
      rcases cases i with h | h | h | h | h <;> rw [h]
      · rw [va]; exact xa2
      · rw [vb]; exact xb2
      · rw [vc]; exact le_trans c2 (min_le_left _ _)
      · rw [vd]; exact le_trans d2 (min_le_left _ _)
      · rw [ve]; exact le_trans e2 (min_le_left _ _)
  refine ⟨x, Or.inl xcore, {a, b}, ⟨a, by simp⟩, ?_, ?_⟩
  · rw [sum_pair ab, va, vb, sab]; rfl
  · intro i hi
    rcases mem_insert.1 hi with h | h
    · rw [h, va]; exact xa1
    · rw [mem_singleton.1 h, vb]; exact xb1

lemma E3 (H : Hyp v) (s : Fin 5 → Fin 5) {y : Fin 5 → ℝ} (yi : y ∈ imputations v)
    (hy : y ∉ W v s) (hk : ∀ k, f v k ≤ y k)
    (hp : ∀ a b : Fin 5, a ≠ b → w v a b ≤ y a + y b) :
    ∃ x ∈ W v s, Dominates v x y := by
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have yp : ∀ k, p v k ≤ y k := fun k => max_le (hk k) (y0 k)
  have ys : ∑ i, y i = 1 := by rw [yi.1, H.one]
  obtain ⟨r, hr⟩ : ∃ r, m v r < y r := by
    by_contra hc
    exact hy (Or.inl (mk_core H ys y0 hp (fun r => not_lt.1 (fun h => hc ⟨r, h⟩))))
  obtain ⟨a, b, c, d, n⟩ := four_more r
  have nn := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at nn
  obtain ⟨⟨ra, rb, rc, rd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := nn
  have perm : ∀ a' b' c' d' e' : Fin 5, a' ≠ b' → a' ≠ c' → a' ≠ d' → a' ≠ e' → b' ≠ c' →
      b' ≠ d' → b' ≠ e' → c' ≠ d' → c' ≠ e' → d' ≠ e' → [a', b', c', d', e'].Nodup := by
    intros; simp [*]
  have sy := sum5 n y
  rw [ys] at sy
  have lt : ∀ i j k l : Fin 5, [r, i, j, k, l].Nodup → 1 = y r + y i + y j + y k + y l →
      y i < m v i := by
    intro i j k l n5 s5
    by_contra hc
    have h7 := H.h7 r i j k l n5
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n5
    obtain ⟨-, -, ⟨jk, jl⟩, kl⟩ := n5
    linarith [hp j k jk, hp j l jl, hp k l kl, not_lt.1 hc]
  have la := lt a b c d n sy
  have lb := lt b a c d (perm _ _ _ _ _ rb ra rc rd (Ne.symm ab) bc bd ac ad cd) (by linarith)
  have lc := lt c a b d (perm _ _ _ _ _ rc ra rb rd (Ne.symm ac) (Ne.symm bc) cd ab ad bd) (by linarith)
  have ld := lt d a b c (perm _ _ _ _ _ rd ra rb rc (Ne.symm ad) (Ne.symm bd) (Ne.symm cd) ab ac bc)
    (by linarith)
  set N := y r - m v r with hN
  set D := (m v a - y a) + (m v b - y b) + (m v c - y c) + (m v d - y d) with hD
  have N0 : 0 < N := by linarith
  have mall : 1 ≤ m v r + m v a + m v b + m v c + m v d := by
    have h2 := H.h2 a b r c d (perm _ _ _ _ _ ab (Ne.symm ra) ac ad (Ne.symm rb) bc bd rc rd cd)
    have h3 := L3m H ab
    linarith
  have ND : N ≤ D := by linarith
  have D0 : 0 < D := lt_of_lt_of_le N0 ND
  set l := N / D with hl
  have l0 : 0 < l := div_pos N0 D0
  have l1 : l ≤ 1 := by rw [hl, div_le_one D0]; exact ND
  have lD : l * D = N := by rw [hl]; field_simp
  set x : Fin 5 → ℝ := fun i => if i = r then m v r else y i + l * (m v i - y i) with hx
  have xr : x r = m v r := by simp [hx]
  have xo : ∀ i, i ≠ r → x i = y i + l * (m v i - y i) := fun i h => by simp [hx, h]
  have cases : ∀ i, i = r ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by
    have : ∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup → ∀ i,
        i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by decide
    exact this r a b c d n
  have lti : ∀ i, i ≠ r → y i < m v i := by
    intro i h
    rcases cases i with g | g | g | g | g
    · exact absurd g h
    all_goals rw [g]; assumption
  have gt : ∀ i, i ≠ r → y i < x i := fun i h => by
    rw [xo i h]; have := mul_pos l0 (sub_pos.2 (lti i h)); linarith
  have le : ∀ i, x i ≤ m v i := by
    intro i
    by_cases h : i = r
    · rw [h, xr]
    · rw [xo i h]
      have := mul_le_of_le_one_left (sub_pos.2 (lti i h)).le l1
      linarith
  have xs : ∑ i, x i = 1 := by
    have : x r + x a + x b + x c + x d = m v r + (y a + y b + y c + y d) + l * D := by
      rw [xr, xo a (Ne.symm ra), xo b (Ne.symm rb), xo c (Ne.symm rc), xo d (Ne.symm rd), hD]; ring
    rw [sum5 n x, this, lD]; linarith
  have xp : ∀ i, i ≠ r → w v i r ≤ x i + x r := by
    intro i h
    have h1 := H.h1 r i (Ne.symm h)
    rw [ws (v := v) r i] at h1
    rw [xr]; linarith [yp i, gt i h]
  have xcore : x ∈ core v := by
    apply mk_core H xs
    · intro i
      by_cases h : i = r
      · rw [h, xr]; exact m0 H r
      · linarith [y0 i, gt i h]
    · intro i j ij
      by_cases hi : i = r
      · rw [hi] at ij ⊢
        have := xp j (Ne.symm ij)
        rw [ws (v := v) r j]; linarith
      by_cases hj : j = r
      · rw [hj]; exact xp i hi
      linarith [hp i j ij, gt i hi, gt j hj]
    · exact le
  refine ⟨x, Or.inl xcore, univ.erase r, ⟨a, by simp [(Ne.symm ra)]⟩, ?_, ?_⟩
  · have := Finset.sum_erase_add univ x (mem_univ r)
    rw [xs, xr] at this
    have mr : v (univ.erase r) = 1 - m v r := by unfold m; ring
    linarith
  · intro i hi
    exact gt i (mem_erase.1 hi).1

/-! ### Theorem M5 -/

theorem stableM5 (H : Hyp v) (s : Fin 5 → Fin 5) (hs : ∀ k, 0 < f v k → s k ≠ k) :
    IsStable v (W v s) := by
  have sub : W v s ⊆ imputations v := by
    rintro x (hx | ⟨k, hf, hx⟩)
    · exact hx.1
    · exact seg_imp H (hs k hf).symm hf hx
  refine ⟨sub, fun y yi => ⟨fun hy => ?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, hd⟩
    exact internal H s hs hx hy hd
  · by_contra hy
    apply h
    by_cases h1 : ∃ k, y k < f v k
    · obtain ⟨k, hk⟩ := h1
      exact E1 H s hs yi hy hk
    have hk : ∀ k, f v k ≤ y k := fun k => not_lt.1 (fun h => h1 ⟨k, h⟩)
    by_cases h2 : ∃ a b : Fin 5, a ≠ b ∧ y a + y b < w v a b
    · obtain ⟨a, b, ab, hv⟩ := h2
      exact E2 H s yi hk ab hv
    exact E3 H s yi hy hk (fun a b ab => not_lt.1 (fun h => h2 ⟨a, b, ab, h⟩))

theorem solvableM5 (H : Hyp v) : Solvable v := by
  have h : ∀ k : Fin 5, k + 1 ≠ k := by decide
  exact ⟨_, stableM5 H (fun k => k + 1) (fun k _ => h k)⟩

/-! ### a member game with non-trivial segments -/

/-- symmetric game: coalitions of size 2, 3, 4, 5 are worth 2/5, 3/5, 4/5, 1 -/
noncomputable def val : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 2 / 5
  | 3 => 3 / 5
  | 4 => 4 / 5
  | _ => 1

noncomputable def game : Finset (Fin 5) → ℝ := fun S => val S.card

lemma game_w {a b : Fin 5} (h : a ≠ b) : w game a b = 2 / 5 := by
  unfold w game; rw [card_pair h]; rfl

lemma game_m (i : Fin 5) : m game i = 1 / 5 := by
  have : (univ.erase i : Finset (Fin 5)).card = 4 := by simp
  unfold m game; rw [this]; norm_num [val]

lemma game_f (k : Fin 5) : f game k = 1 / 5 := by
  have : (univ.erase k : Finset (Fin 5)).card = 4 := by simp
  unfold f
  rw [Finset.sum_congr rfl (g := fun _ => (2 : ℝ) / 5)
    (fun j hj => game_w (Ne.symm (mem_erase.1 hj).1)), sum_const, this]
  norm_num

lemma game_p (k : Fin 5) : p game k = 1 / 5 := by
  unfold p; rw [game_f]; norm_num

lemma game_hyp : Hyp game := by
  have ne5 : ∀ a b i j k : Fin 5, [a, b, i, j, k].Nodup → a ≠ b ∧ a ≠ i ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S T h
    have h1 : (S ∪ T).card = S.card + T.card := card_union_of_disjoint h
    have h2 : (S ∪ T).card ≤ 5 := card_finset_fin_le _
    unfold game; rw [h1]
    have key : ∀ i j : ℕ, i + j ≤ 5 → val i + val j ≤ val (i + j) := by
      intro i j hij
      have hi : i ≤ 5 := by omega
      have hj : j ≤ 5 := by omega
      interval_cases i <;> interval_cases j <;> first | omega | norm_num [val]
    exact key _ _ (h1 ▸ h2)
  · intro i; simp [game, val]
  · simp [game, val]
  · intro a b h; rw [game_w h, game_m, game_p]; norm_num
  · intro a b i j k n
    rw [game_w (ne5 a b i j k n).1, game_m, game_m, game_m]; norm_num
  · intro a b i j k n
    obtain ⟨h1, h2, h3, h4, h5⟩ := ne5 a b i j k n
    rw [game_w h5, game_w h2, game_w h1, game_p]; norm_num
  · intro a b i j k n h
    rw [game_f] at h; norm_num at h
  · intro a b c n
    have c3 : ({a, b, c} : Finset (Fin 5)).card = 3 := by
      have h : ({a, b, c} : Finset (Fin 5)) = [a, b, c].toFinset := by simp
      rw [h, List.toFinset_card_of_nodup n]; rfl
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨ab, ac, -⟩, ⟨bc, -⟩, -⟩ := n
    rw [game_w ab, game_w ac, game_w bc]
    unfold game; rw [c3]; norm_num [val]
  · intro k j h _; rw [game_f, game_w h]; norm_num
  · intro a b i j k n
    obtain ⟨h1, h2, h3, h4, h5⟩ := ne5 a b i j k n
    rw [game_w h3, game_w h4, game_w h5, game_m, game_m]; norm_num

theorem game_solvable : Solvable game := solvableM5 game_hyp

theorem game_has_segments : ∀ k, 0 < f game k := fun k => by rw [game_f]; norm_num

#print axioms stableM5
#print axioms solvableM5
#print axioms game_solvable

end VNM.M5
