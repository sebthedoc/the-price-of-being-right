import M5

/-!
Theorem M5-arm (RULE s.49, `results/EXISTENCE.md` Appendix GG): triangle arms for players with one bad
triple. For each bad `k` the two other players of the bad triple are named `a k`, `b k`; `a k` is the
traded one. Any number of bad players. Referee's wording: exactly one traded segment per bad player.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace VNM.Arm

open VNM.M5 (w m f Seg sum5 f3 ws three_more two_more four_more sum3 card_cases seg_get seg_ge seg_k
  core_pair sum_lt)

variable {v : Finset (Fin 5) → ℝ}

/-- the bad players and, for each, the other two players of the bad triple; `a k` is traded -/
structure Arms where
  B : Finset (Fin 5)
  a : Fin 5 → Fin 5
  b : Fin 5 → Fin 5

variable {A : Arms}

noncomputable def s2 (v : Finset (Fin 5) → ℝ) (A : Arms) (k : Fin 5) : ℝ :=
  w v k (A.a k) + w v k (A.b k) - v {k, A.a k, A.b k}

noncomputable def s1 (v : Finset (Fin 5) → ℝ) (A : Arms) (k : Fin 5) : ℝ := (3 * f v k - s2 v A k) / 2

/-- `s1` for a bad player, `f` for a good one -/
noncomputable def z (v : Finset (Fin 5) → ℝ) (A : Arms) (k : Fin 5) : ℝ :=
  if k ∈ A.B then s1 v A k else f v k

noncomputable def apex (v : Finset (Fin 5) → ℝ) (k : Fin 5) : Fin 5 → ℝ :=
  fun i => if i = k then f v k else w v k i - f v k

/-- conditions K0 to K7 at one bad player `k` (K8 of the text is not needed) -/
structure Bad (v : Finset (Fin 5) → ℝ) (A : Arms) (k : Fin 5) : Prop where
  nd : [k, A.a k, A.b k].Nodup
  isbad : w v k (A.a k) + w v k (A.b k) - f v k < v {k, A.a k, A.b k}
  k0 : v {k, A.a k, A.b k} ≤ w v k (A.a k) + w v k (A.b k)
  k1m : s1 v A k ≤ m v k
  k1w : ∀ j, j ≠ k → s1 v A k ≤ w v k j
  k2 : w v (A.a k) (A.b k) + s1 v A k ≤ v {k, A.a k, A.b k}
  k3 : ∀ j, j ≠ k → j ≠ A.a k → j ≠ A.b k →
    w v (A.a k) j + 2 * s1 v A k ≤ w v k (A.a k) + w v k j ∧
    w v (A.b k) j + 2 * s1 v A k ≤ w v k (A.b k) + w v k j
  k4 : ∀ i j, [k, i, j].Nodup → ({k, i, j} : Finset (Fin 5)) ≠ {k, A.a k, A.b k} →
    v {k, i, j} ≤ w v k i + w v k j - s1 v A k
  k5 : w v k (A.a k) - s2 v A k ≤ m v (A.a k) ∧ w v k (A.b k) - s2 v A k ≤ m v (A.b k)
  k6 : ∀ c d, [k, A.a k, A.b k, c, d].Nodup →
    v {A.a k, c, d} ≤ 1 - v {k, A.a k, A.b k} + w v k (A.a k) - s1 v A k ∧
    v {A.b k, c, d} ≤ 1 - v {k, A.a k, A.b k} + w v k (A.b k) - s1 v A k
  k7 : ∀ p q r t, [k, p, q, r, t].Nodup → w v p q + w v r t + s1 v A k ≤ 1

/-- The hypotheses of s.49. -/
structure Hyp (v : Finset (Fin 5) → ℝ) (A : Arms) : Prop where
  sa : Superadditive v
  zero : ZeroNormalised v
  one : v univ = 1
  fpos : ∀ k, 0 < f v k
  good : ∀ h, h ∉ A.B → apex v h ∈ core v
  bad : ∀ k, k ∈ A.B → Bad v A k
  x : ∀ k k', k ∈ A.B → k' ∈ A.B → k ≠ k' → s1 v A k + s1 v A k' ≤ w v k k'
  h8 : ∀ k k' i j l : Fin 5, k ∈ A.B → k' ∈ A.B → [k, k', i, j, l].Nodup →
    w v i j + w v i l + w v j l ≤ 2 * (1 - w v k k')
  h1 : ∀ a b : Fin 5, a ≠ b → w v a b ≤ m v a + f v b
  h2 : ∀ a b i j k : Fin 5, [a, b, i, j, k].Nodup → 1 - w v a b ≤ m v i + m v j + m v k
  h3 : ∀ a b i j k : Fin 5, [a, b, i, j, k].Nodup → w v j k + w v a i + w v a b ≤ 1 + f v a
  h7 : ∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup →
    1 - max (v {c, d, e}) ((w v c d + w v c e + w v d e) / 2) ≤ m v a + m v b
  c1 : ∀ i j k d e : Fin 5, [i, j, k, d, e].Nodup → v {i, j, k} + w v d i + w v e j ≤ 1 + w v i j
  c2 : ∀ i j k d e : Fin 5, [i, j, k, d, e].Nodup → v {i, j, k} + w v d i + 2 * f v e ≤ 1 + w v e i
  c6 : ∀ i j k d e : Fin 5, [i, j, k, d, e].Nodup →
    (v {i, j, k} + w v d i + w v e i - 1) / 2 + (v {i, j, k} + w v d j + w v e j - 1) / 2 ≤ w v i j

/-! ### the set -/

/-- the triangle of `k` -/
def Delta (v : Finset (Fin 5) → ℝ) (A : Arms) (k : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | (∀ c, c ≠ k → c ≠ A.a k → c ≠ A.b k → x c = w v k c - s1 v A k) ∧ ∑ i, x i = 1 ∧
    x k ≤ s1 v A k ∧ x (A.a k) ≤ w v k (A.a k) - s2 v A k ∧ x (A.b k) ≤ w v k (A.b k) - s2 v A k}

/-- the traded segment of `k`: `a k` is traded -/
def Sig (v : Finset (Fin 5) → ℝ) (A : Arms) (k : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ s2 v A k ∧ x k = t ∧ x (A.a k) = w v k (A.a k) - t ∧
    x (A.b k) = w v k (A.b k) - s2 v A k ∧
    ∀ c, c ≠ k → c ≠ A.a k → c ≠ A.b k → x c = w v k c - s1 v A k}

/-- core and the M5 segments of the good players -/
def Good (v : Finset (Fin 5) → ℝ) (A : Arms) (s : Fin 5 → Fin 5) : Set (Fin 5 → ℝ) :=
  core v ∪ {x | ∃ h, h ∉ A.B ∧ x ∈ Seg v h (s h)}

/-- the whole set -/
def K (v : Finset (Fin 5) → ℝ) (A : Arms) (s : Fin 5 → Fin 5) : Set (Fin 5 → ℝ) :=
  Good v A s ∪ {x | ∃ k, k ∈ A.B ∧ (x ∈ Delta v A k ∨ x ∈ Sig v A k)}

/-! ### basic facts -/

lemma nonneg (H : Hyp v A) {S : Finset (Fin 5)} (hS : S.Nonempty) : 0 ≤ v S := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => rw [H.zero]
  | cons a s ha hs ih =>
    have := H.sa {a} s (by simpa using ha)
    rw [H.zero a] at this
    rw [Finset.cons_eq_insert, Finset.insert_eq]; linarith

lemma mono (H : Hyp v A) {S T : Finset (Fin 5)} (hS : S.Nonempty) (h : S ⊆ T) : v S ≤ v T := by
  rcases (T \ S).eq_empty_or_nonempty with h0 | h0
  · have : T = S := Subset.antisymm (sdiff_eq_empty_iff_subset.1 h0) h
    rw [this]
  · have h1 := H.sa S (T \ S) disjoint_sdiff
    rw [union_sdiff_of_subset h] at h1
    linarith [nonneg H h0]

lemma two_pairs (H : Hyp v A) {a b c d : Fin 5} (h : [a, b, c, d].Nodup)
    {T : Finset (Fin 5)} (hT : ({a, b} ∪ {c, d} : Finset (Fin 5)) ⊆ T) :
    w v a b + w v c d ≤ v T := by
  have hd : Disjoint ({a, b} : Finset (Fin 5)) {c, d} := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    obtain ⟨⟨-, ac, ad, -⟩, ⟨bc, bd, -⟩, -⟩ := h
    simp [Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd]
  exact le_trans (H.sa _ _ hd) (mono H ⟨a, by simp⟩ hT)

lemma two_le (H : Hyp v A) {a b c d : Fin 5} (h : [a, b, c, d].Nodup) : w v a b + w v c d ≤ 1 := by
  have := two_pairs H h (subset_univ _)
  rwa [H.one] at this

lemma w0 (H : Hyp v A) (a b : Fin 5) : 0 ≤ w v a b := nonneg H ⟨a, by simp⟩

lemma m0 (H : Hyp v A) (i : Fin 5) : 0 ≤ m v i := by
  have : v (univ.erase i) ≤ v univ := by
    have h : (univ.erase i : Finset (Fin 5)).Nonempty := by
      revert i; decide
    exact mono H h (subset_univ _)
  unfold m; rw [H.one] at this; linarith

lemma m1 (H : Hyp v A) (i : Fin 5) : m v i ≤ 1 := by
  have h : (univ.erase i : Finset (Fin 5)).Nonempty := by
    revert i; decide
  unfold m; linarith [nonneg H h]

/-! ### apexes of good players and the bad triple -/

lemma H6 (H : Hyp v A) {h j : Fin 5} (hg : h ∉ A.B) (hj : h ≠ j) : f v h ≤ w v h j := by
  have := (H.good h hg).1.2 j
  rw [H.zero] at this
  simp only [apex, if_neg hj.symm] at this
  linarith

lemma H5g (H : Hyp v A) {h a b : Fin 5} (hg : h ∉ A.B) (n : [h, a, b].Nodup) :
    v {h, a, b} ≤ w v h a + w v h b - f v h := by
  have c := (H.good h hg).2 {h, a, b}
  rw [sum3 n] at c
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at n
  obtain ⟨⟨ha, hb⟩, -⟩ := n
  simp only [apex, if_true, if_neg (Ne.symm ha), if_neg (Ne.symm hb)] at c
  linarith


lemma core_nn {x : Fin 5 → ℝ} (H : Hyp v A) (hx : x ∈ core v) : ∀ i, 0 ≤ x i := by
  intro i; have := hx.1.2 i; rwa [H.zero] at this

lemma core_m (H : Hyp v A) {x : Fin 5 → ℝ} (hx : x ∈ core v) (r : Fin 5) : x r ≤ m v r := by
  have h1 := hx.2 (univ.erase r)
  have h2 := Finset.sum_erase_add univ x (mem_univ r)
  rw [hx.1.1, H.one] at h2
  unfold m; linarith

lemma L2c (H : Hyp v A) {x : Fin 5 → ℝ} (hx : x ∈ core v) (k : Fin 5) : f v k ≤ x k := by
  obtain ⟨a, b, c, d, n⟩ := four_more k
  have e := f3 (v := v) n
  have s := sum5 n x
  rw [hx.1.1, H.one] at s
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  obtain ⟨⟨ka, kb, kc, kd, -⟩, -⟩ := n
  linarith [core_pair hx ka, core_pair hx kb, core_pair hx kc, core_pair hx kd]

/-- every core point gives a bad player at least `s1` -/
lemma core_s1 (H : Hyp v A) {k : Fin 5} (hk : k ∈ A.B) {x : Fin 5 → ℝ} (hx : x ∈ core v) :
    s1 v A k ≤ x k := by
  have nd := (H.bad k hk).nd
  have n' := nd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at n'
  obtain ⟨⟨ka, kb⟩, ab⟩ := n'
  obtain ⟨c, d, n⟩ := two_more _ _ _ nd
  have e := f3 (v := v) n
  have s := sum5 n x
  rw [hx.1.1, H.one] at s
  have t := hx.2 {k, A.a k, A.b k}
  rw [sum3 nd] at t
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  obtain ⟨⟨-, -, kc, kd, -⟩, -⟩ := n
  have p1 := core_pair hx kc
  have p2 := core_pair hx kd
  unfold s1 s2
  linarith

lemma sb (H : Hyp v A) {k : Fin 5} (hk : k ∈ A.B) :
    0 ≤ s2 v A k ∧ s2 v A k < f v k ∧ f v k < s1 v A k := by
  have B := H.bad k hk
  have h0 := B.k0
  have h1 := B.isbad
  have a : 0 ≤ s2 v A k := by unfold s2; linarith
  have b : s2 v A k < f v k := by unfold s2; linarith
  refine ⟨a, b, ?_⟩
  unfold s1; linarith

lemma z_bad {k : Fin 5} (hk : k ∈ A.B) : z v A k = s1 v A k := if_pos hk
lemma z_good {k : Fin 5} (hk : k ∉ A.B) : z v A k = f v k := if_neg hk

lemma fz (H : Hyp v A) (k : Fin 5) : f v k ≤ z v A k := by
  by_cases hk : k ∈ A.B
  · rw [z_bad hk]; exact (sb H hk).2.2.le
  · rw [z_good hk]

lemma zm (H : Hyp v A) (k : Fin 5) : z v A k ≤ m v k := by
  by_cases hk : k ∈ A.B
  · rw [z_bad hk]; exact (H.bad k hk).k1m
  · rw [z_good hk]
    have h := core_m H (H.good k hk) k
    simpa [apex] using h

lemma zw (H : Hyp v A) {k j : Fin 5} (kj : k ≠ j) : z v A k ≤ w v k j := by
  by_cases hk : k ∈ A.B
  · rw [z_bad hk]; exact (H.bad k hk).k1w j kj.symm
  · rw [z_good hk]; exact H6 H hk kj

lemma zz (H : Hyp v A) {a b : Fin 5} (ab : a ≠ b) : z v A a + z v A b ≤ w v a b := by
  have good : ∀ h k : Fin 5, h ∉ A.B → h ≠ k → f v h + z v A k ≤ w v h k := by
    intro h k hg hk
    have key : z v A k ≤ apex v h k := by
      by_cases hkb : k ∈ A.B
      · rw [z_bad hkb]; exact core_s1 H hkb (H.good h hg)
      · rw [z_good hkb]; exact L2c H (H.good h hg) k
    simp only [apex, if_neg hk.symm] at key
    linarith
  by_cases ha : a ∈ A.B
  · by_cases hb : b ∈ A.B
    · rw [z_bad ha, z_bad hb]; exact H.x a b ha hb ab
    · have := good b a hb ab.symm
      rw [z_good hb]
      linarith [ws (v := v) a b]
  · rw [z_good ha]; exact good a b ha ab

lemma L1 (H : Hyp v A) (k : Fin 5) : f v k ≤ m v k := (fz H k).trans (zm H k)

lemma L0 (H : Hyp v A) {h k : Fin 5} (hk : h ≠ k) : f v h + f v k ≤ w v h k := by
  linarith [zz H hk, fz H h, fz H k]

lemma h1 (H : Hyp v A) {a b : Fin 5} (ab : a ≠ b) : w v a b ≤ m v a + f v b := H.h1 a b ab

lemma L3m (H : Hyp v A) {a b : Fin 5} (ab : a ≠ b) : w v a b ≤ m v a + m v b := by
  linarith [h1 H ab, L1 H b]

lemma L3T (H : Hyp v A) {a b i j k : Fin 5} (n : [a, b, i, j, k].Nodup) :
    w v i j + w v i k + w v j k ≤ 2 * (1 - w v a b) := by
  have key : ∀ a b : Fin 5, [a, b, i, j, k].Nodup → a ∉ A.B →
      w v i j + w v i k + w v j k ≤ 2 * (1 - w v a b) := by
    intro a b n hg
    have c := H.good a hg
    have n4 : [a, i, j, k, b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have e := f3 (v := v) n4
    have n2 : [a, b, j, i, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have n3 : [a, b, k, i, j].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have q1 := H.h3 a b i j k n
    have q2 := H.h3 a b j i k n2
    have q3 := H.h3 a b k i j n3
    linarith
  by_cases ha : a ∉ A.B
  · exact key a b n ha
  by_cases hb : b ∉ A.B
  · have n' : [b, a, i, j, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    rw [ws (v := v) a b]; exact key b a n' hb
  exact H.h8 a b i j k (not_not.1 ha) (not_not.1 hb) n

lemma sup32 (H : Hyp v A) {a b c d e : Fin 5} (n : [a, b, c, d, e].Nodup) :
    v {a, b, c} + w v d e ≤ 1 := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  have hd : Disjoint ({a, b, c} : Finset (Fin 5)) {d, e} := by
    rw [Finset.disjoint_left]
    intro t ht
    simp only [mem_insert, mem_singleton] at ht ⊢
    rcases ht with rfl | rfl | rfl <;> tauto
  have h := (H.sa _ _ hd).trans (mono H ⟨a, by simp⟩ (subset_univ _))
  rwa [H.one] at h

/-! ### one, two and three triples through a player -/

lemma np {a b c d : Fin 5} (h1 : a ≠ c) (h2 : a ≠ d) : ({a, b} : Finset (Fin 5)) ≠ {c, d} := by
  intro e
  have h : a ∈ ({c, d} : Finset (Fin 5)) := e ▸ mem_insert_self _ _
  rcases mem_insert.1 h with h | h
  · exact h1 h
  · exact h2 (mem_singleton.1 h)

/-- every triple of a bad player is at most `pairs - s2`, and `pairs - s1` unless it is the bad one -/
lemma K4all (H : Hyp v A) {k i j : Fin 5} (hk : k ∈ A.B) (n : [k, i, j].Nodup) :
    v {k, i, j} ≤ w v k i + w v k j - s2 v A k ∧
    (({k, i, j} : Finset (Fin 5)) ≠ {k, A.a k, A.b k} →
      v {k, i, j} ≤ w v k i + w v k j - s1 v A k) := by
  have B := H.bad k hk
  have s := sb H hk
  refine ⟨?_, fun h => B.k4 i j n h⟩
  by_cases h : ({k, i, j} : Finset (Fin 5)) = {k, A.a k, A.b k}
  · have n' := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n'
    obtain ⟨⟨ki, kj⟩, ij⟩ := n'
    have nd := B.nd
    have e1 : w v k i + w v k j = w v k (A.a k) + w v k (A.b k) := by
      have e : ∑ t ∈ ({k, i, j} : Finset (Fin 5)), w v k t
          = ∑ t ∈ ({k, A.a k, A.b k} : Finset (Fin 5)), w v k t := by rw [h]
      rw [sum3 n, sum3 nd] at e
      linarith
    rw [h, e1]; unfold s2; linarith
  · have := B.k4 i j n h
    linarith [s.1, s.2.1, s.2.2]

lemma one (H : Hyp v A) {k a b : Fin 5} (n : [k, a, b].Nodup) :
    v {k, a, b} ≤ w v k a + w v k b - 3 * f v k + 2 * z v A k := by
  by_cases hk : k ∈ A.B
  · have := (K4all H hk n).1
    rw [z_bad hk]; unfold s1; linarith
  · have := H5g H hk n
    rw [z_good hk]; linarith

lemma two (H : Hyp v A) {k a b c d : Fin 5} (n : [k, a, b].Nodup) (n' : [k, c, d].Nodup)
    (ne : ({a, b} : Finset (Fin 5)) ≠ {c, d}) :
    v {k, a, b} + v {k, c, d} ≤ w v k a + w v k b + w v k c + w v k d - 3 * f v k + z v A k := by
  by_cases hk : k ∈ A.B
  · have x := K4all H hk n
    have y := K4all H hk n'
    have s := sb H hk
    have e : s1 v A k = (3 * f v k - s2 v A k) / 2 := rfl
    rw [z_bad hk]
    by_cases t : ({k, a, b} : Finset (Fin 5)) = {k, A.a k, A.b k}
    · have t' : ({k, c, d} : Finset (Fin 5)) ≠ {k, A.a k, A.b k} := by
        intro u
        have nn := n
        have nn' := n'
        simp only [List.nodup_cons, List.mem_cons, not_or] at nn nn'
        have h := congrArg (fun S => S.erase k) (t.trans u.symm)
        rw [erase_insert (by simp [nn.1.1, nn.1.2]), erase_insert (by simp [nn'.1.1, nn'.1.2])] at h
        exact ne h
      linarith [x.1, y.2 t']
    · linarith [x.2 t, y.1]
  · have x := H5g H hk n
    have y := H5g H hk n'
    rw [z_good hk]; linarith

lemma three (H : Hyp v A) {k a b c d e g : Fin 5} (n : [k, a, b].Nodup) (n' : [k, c, d].Nodup)
    (n'' : [k, e, g].Nodup) (p : ({a, b} : Finset (Fin 5)) ≠ {c, d})
    (q : ({a, b} : Finset (Fin 5)) ≠ {e, g}) (r : ({c, d} : Finset (Fin 5)) ≠ {e, g}) :
    v {k, a, b} + v {k, c, d} + v {k, e, g} ≤
      w v k a + w v k b + w v k c + w v k d + w v k e + w v k g - 3 * f v k := by
  by_cases hk : k ∈ A.B
  · have x := K4all H hk n
    have y := K4all H hk n'
    have u := K4all H hk n''
    have s := sb H hk
    have e1 : s1 v A k = (3 * f v k - s2 v A k) / 2 := rfl
    have inj : ∀ {p q g l : Fin 5}, [k, p, q].Nodup → [k, g, l].Nodup →
        ({p, q} : Finset (Fin 5)) ≠ {g, l} → ({k, p, q} : Finset (Fin 5)) = {k, A.a k, A.b k} →
        ({k, g, l} : Finset (Fin 5)) ≠ {k, A.a k, A.b k} := by
      intro p q g l m m' ne t t'
      simp only [List.nodup_cons, List.mem_cons, not_or] at m m'
      have h := congrArg (fun S => S.erase k) (t.trans t'.symm)
      rw [erase_insert (by simp [m.1.1, m.1.2]), erase_insert (by simp [m'.1.1, m'.1.2])] at h
      exact ne h
    by_cases t : ({k, a, b} : Finset (Fin 5)) = {k, A.a k, A.b k}
    · linarith [x.1, y.2 (inj n n' p t), u.2 (inj n n'' q t)]
    by_cases t2 : ({k, c, d} : Finset (Fin 5)) = {k, A.a k, A.b k}
    · linarith [x.2 t, y.1, u.2 (inj n' n'' r t2)]
    linarith [x.2 t, y.2 t2, u.1]
  · have x := H5g H hk n
    have y := H5g H hk n'
    have u := H5g H hk n''
    linarith

lemma share (H : Hyp v A) {k a b c d : Fin 5} (n : [k, a, b, c, d].Nodup) :
    v {k, a, b} + v {k, c, d} ≤ 1 + z v A k := by
  have e := f3 (v := v) n
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  have := two H (k := k) (a := a) (b := b) (c := c) (d := d) (by simp [*]) (by simp [*])
    (np (by simp [*]) (by simp [*]))
  linarith

lemma alpha (H : Hyp v A) {a b c : Fin 5} (n : [a, b, c].Nodup) : v {a, b, c} ≤ m v a + w v b c := by
  have nb : [b, a, c].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
  have n' := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at n'
  obtain ⟨⟨ab, ac⟩, bc⟩ := n'
  have e : ({b, a, c} : Finset (Fin 5)) = {a, b, c} := by
    ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
  have hw := h1 H (a := a) (b := b) ab
  have s := ws (v := v) b a
  by_cases hb : b ∈ A.B
  · have B := H.bad b hb
    have sbb := sb H hb
    have x := K4all H hb nb
    by_cases t : ({b, a, c} : Finset (Fin 5)) = {b, A.a b, A.b b}
    · have am : a ∈ ({b, A.a b, A.b b} : Finset (Fin 5)) := t ▸ by simp
      have eq : v {b, A.a b, A.b b} = w v b a + w v b c - s2 v A b := by
        have nd := B.nd
        have es : ∑ q ∈ ({b, a, c} : Finset (Fin 5)), w v b q
            = ∑ q ∈ ({b, A.a b, A.b b} : Finset (Fin 5)), w v b q := by rw [t]
        rw [sum3 nb, sum3 nd] at es
        unfold s2; linarith
      have k5 : w v b a - s2 v A b ≤ m v a := by
        simp only [mem_insert, mem_singleton] at am
        rcases am with h | h | h
        · exact absurd h ab
        · rw [h]; exact B.k5.1
        · rw [h]; exact B.k5.2
      rw [← e, t, eq]; linarith
    · have := x.2 t
      rw [e] at this
      linarith [sbb.2.2]
  · have := H5g H hb nb
    rw [e] at this
    linarith

lemma K7z (H : Hyp v A) {k p q r t : Fin 5} (n : [k, p, q, r, t].Nodup) :
    w v p q + w v r t + z v A k ≤ 1 := by
  by_cases hk : k ∈ A.B
  · rw [z_bad hk]; exact (H.bad k hk).k7 p q r t n
  · rw [z_good hk]
    have n' : [p, q, k, r, t].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢
      obtain ⟨⟨a1, a2, a3, a4, -⟩, ⟨b1, b2, b3, -⟩, ⟨c1, c2, -⟩, ⟨d1, -⟩, -⟩ := n
      exact ⟨⟨b1, Ne.symm a1, b2, b3, by simp⟩, ⟨Ne.symm a2, c1, c2, by simp⟩,
        ⟨a3, a4, by simp⟩, ⟨d1, by simp⟩, by simp, List.nodup_nil⟩
    have h := H.h3 p q k r t n'
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    have := L0 H (h := p) (k := k) (Ne.symm n.1.1)
    linarith

lemma H3f (H : Hyp v A) {k i j a b : Fin 5} (hg : k ∉ A.B) (h : [k, i, j, a, b].Nodup) :
    w v i j ≤ w v k i + w v k j - 2 * f v k := by
  have h' : [k, a, b, i, j].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢; tauto
  have h1 := H.h3 k a b i j h'
  rw [ws (v := v) k b] at h1
  have h2 := f3 (v := v) h
  rw [ws (v := v) k b] at h2
  linarith

/-! ### membership in the core -/



lemma mk_core (H : Hyp v A) {x : Fin 5 → ℝ} (hs : ∑ i, x i = 1) (h0 : ∀ i, 0 ≤ x i)
    (hp : ∀ a b : Fin 5, a ≠ b → w v a b ≤ x a + x b) (hm : ∀ r, x r ≤ m v r)
    (ht : ∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ x a + x b + x c) : x ∈ core v := by
  have he : v ∅ ≤ 0 := by
    have := H.sa ∅ ∅ (disjoint_empty_left _)
    rw [empty_union] at this; linarith
  refine ⟨⟨by rw [H.one]; exact hs, fun i => by rw [H.zero]; exact h0 i⟩, fun S => ?_⟩
  rcases card_cases S with rfl | ⟨a, rfl⟩ | ⟨a, b, ab, rfl⟩ | ⟨a, b, c, n, rfl⟩ | ⟨r, rfl⟩ | rfl
  · simpa using he
  · rw [H.zero, sum_singleton]; exact h0 a
  · rw [sum_pair ab]; exact hp a b ab
  · rw [sum3 n]; exact ht a b c n
  · have h2 := Finset.sum_erase_add univ x (mem_univ r)
    have := hm r
    unfold m at this; linarith
  · rw [hs, H.one]

lemma tri10 : ∀ i j k : Fin 5, [i, j, k].Nodup →
    ({i, j, k} : Finset (Fin 5)) = {0, 1, 2} ∨ ({i, j, k} : Finset (Fin 5)) = {0, 1, 3} ∨
    ({i, j, k} : Finset (Fin 5)) = {0, 1, 4} ∨ ({i, j, k} : Finset (Fin 5)) = {0, 2, 3} ∨
    ({i, j, k} : Finset (Fin 5)) = {0, 2, 4} ∨ ({i, j, k} : Finset (Fin 5)) = {0, 3, 4} ∨
    ({i, j, k} : Finset (Fin 5)) = {1, 2, 3} ∨ ({i, j, k} : Finset (Fin 5)) = {1, 2, 4} ∨
    ({i, j, k} : Finset (Fin 5)) = {1, 3, 4} ∨ ({i, j, k} : Finset (Fin 5)) = {2, 3, 4} := by
  decide

lemma mk_core5 (H : Hyp v A) {a b c d e : Fin 5} (n : [a, b, c, d, e].Nodup) (x : Fin 5 → ℝ)
    (hs : x a + x b + x c + x d + x e = 1)
    (pab : w v a b ≤ x a + x b) (pac : w v a c ≤ x a + x c) (pad : w v a d ≤ x a + x d)
    (pae : w v a e ≤ x a + x e) (pbc : w v b c ≤ x b + x c) (pbd : w v b d ≤ x b + x d)
    (pbe : w v b e ≤ x b + x e) (pcd : w v c d ≤ x c + x d) (pce : w v c e ≤ x c + x e)
    (pde : w v d e ≤ x d + x e)
    (t1 : v {a, b, c} ≤ x a + x b + x c) (t2 : v {a, b, d} ≤ x a + x b + x d)
    (t3 : v {a, b, e} ≤ x a + x b + x e) (t4 : v {a, c, d} ≤ x a + x c + x d)
    (t5 : v {a, c, e} ≤ x a + x c + x e) (t6 : v {a, d, e} ≤ x a + x d + x e)
    (t7 : v {b, c, d} ≤ x b + x c + x d) (t8 : v {b, c, e} ≤ x b + x c + x e)
    (t9 : v {b, d, e} ≤ x b + x d + x e) (t10 : v {c, d, e} ≤ x c + x d + x e)
    (ca : x a ≤ m v a) (cb : x b ≤ m v b) (cc : x c ≤ m v c) (cd : x d ≤ m v d) (ce : x e ≤ m v e)
    (za : 0 ≤ x a) (zb : 0 ≤ x b) (zc : 0 ≤ x c) (zd : 0 ≤ x d) (ze : 0 ≤ x e) : x ∈ core v := by
  have cases : ∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup → ∀ i,
      i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by decide
  have cs := cases a b c d e n
  refine mk_core H (by rw [sum5 n x]; exact hs) (fun i => ?_) (fun i j ij => ?_) (fun i => ?_)
    (fun i j k n3 => ?_)
  · rcases cs i with h | h | h | h | h <;> rw [h] <;> assumption
  · rcases cs i with h | h | h | h | h <;> rcases cs j with g | g | g | g | g <;>
      rw [h, g] at ij ⊢ <;> first
      | exact absurd rfl ij
      | (linarith only [pab, pac, pad, pae, pbc, pbd, pbe, pcd, pce, pde, ws (v := v) a b,
          ws (v := v) a c, ws (v := v) a d, ws (v := v) a e, ws (v := v) b c, ws (v := v) b d,
          ws (v := v) b e, ws (v := v) c d, ws (v := v) c e, ws (v := v) d e])
  · rcases cs i with h | h | h | h | h <;> rw [h] <;> assumption
  · have gs : ∀ i : Fin 5, ∃ i' : Fin 5, ![a, b, c, d, e] i' = i := by
      intro i
      rcases cs i with h | h | h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩, ⟨4, h.symm⟩]
    obtain ⟨i', rfl⟩ := gs i
    obtain ⟨j', rfl⟩ := gs j
    obtain ⟨k', rfl⟩ := gs k
    set g := ![a, b, c, d, e] with hg
    have n' : [i', j', k'].Nodup := List.Nodup.of_map g n3
    have sm : v {g i', g j', g k'} ≤ ∑ t ∈ ({g i', g j', g k'} : Finset (Fin 5)), x t := by
      have im : ({g i', g j', g k'} : Finset (Fin 5)) = ({i', j', k'} : Finset (Fin 5)).image g := by
        simp only [image_insert, image_singleton]
      have key : ∀ (p q r : Fin 5), [g p, g q, g r].Nodup → v {g p, g q, g r} ≤ x (g p) + x (g q) + x (g r) →
          ({i', j', k'} : Finset (Fin 5)) = {p, q, r} →
          v {g i', g j', g k'} ≤ ∑ t ∈ ({g i', g j', g k'} : Finset (Fin 5)), x t := by
        intro p q r nd le eq
        rw [im, eq]
        simp only [image_insert, image_singleton]
        rw [sum3 nd]; exact le
      have nd : ∀ p q r : Fin 5, [p, q, r].Nodup → [g p, g q, g r].Nodup := by
        have inj : Function.Injective g := by
          rw [hg, ← List.nodup_ofFn]
          simpa using n
        intro p q r h
        exact List.Nodup.map inj h
      rcases tri10 i' j' k' n' with h | h | h | h | h | h | h | h | h | h
      exacts [key 0 1 2 (nd _ _ _ (by decide)) t1 h, key 0 1 3 (nd _ _ _ (by decide)) t2 h,
        key 0 1 4 (nd _ _ _ (by decide)) t3 h, key 0 2 3 (nd _ _ _ (by decide)) t4 h,
        key 0 2 4 (nd _ _ _ (by decide)) t5 h, key 0 3 4 (nd _ _ _ (by decide)) t6 h,
        key 1 2 3 (nd _ _ _ (by decide)) t7 h, key 1 2 4 (nd _ _ _ (by decide)) t8 h,
        key 1 3 4 (nd _ _ _ (by decide)) t9 h, key 2 3 4 (nd _ _ _ (by decide)) t10 h]
    rwa [sum3 n3] at sm

/-! ### small tools -/

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma other5 : ∀ r i j k : Fin 5, i ≠ r → j ≠ r → k ≠ r → [i, j, k].Nodup →
    ∃ l, [i, j, k, r, l].Nodup := by decide

lemma max4 (p q r s : ℝ) : max (max p q) (max r s) = p ∨ max (max p q) (max r s) = q ∨
    max (max p q) (max r s) = r ∨ max (max p q) (max r s) = s := by
  rcases max_choice (max p q) (max r s) with h | h <;> rw [h]
  · rcases max_choice p q with g | g <;> rw [g] <;> simp
  · rcases max_choice r s with g | g <;> rw [g] <;> simp

lemma min4 (p q r s : ℝ) : min (min p q) (min r s) = p ∨ min (min p q) (min r s) = q ∨
    min (min p q) (min r s) = r ∨ min (min p q) (min r s) = s := by
  rcases min_choice (min p q) (min r s) with h | h <;> rw [h]
  · rcases min_choice p q with g | g <;> rw [g] <;> simp
  · rcases min_choice r s with g | g <;> rw [g] <;> simp

lemma max7 (a b c d e g h : ℝ) :
    let M := max a (max b (max c (max d (max e (max g h)))))
    M = a ∨ M = b ∨ M = c ∨ M = d ∨ M = e ∨ M = g ∨ M = h := by
  intro M
  have key : ∀ p q : ℝ, max p q = p ∨ max p q = q := max_choice
  rcases key a (max b (max c (max d (max e (max g h))))) with x | x
  · exact Or.inl x
  rcases key b (max c (max d (max e (max g h)))) with y | y
  · exact Or.inr (Or.inl (x.trans y))
  rcases key c (max d (max e (max g h))) with z | z
  · exact Or.inr (Or.inr (Or.inl (x.trans (y.trans z))))
  rcases key d (max e (max g h)) with s | s
  · exact Or.inr (Or.inr (Or.inr (Or.inl (x.trans (y.trans (z.trans s))))))
  rcases key e (max g h) with t | t
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (x.trans (y.trans (z.trans (s.trans t))))))))
  rcases key g h with u | u
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (x.trans (y.trans (z.trans (s.trans (t.trans u))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (x.trans (y.trans (z.trans (s.trans (t.trans u))))))))))

lemma le7 (a b c d e g h : ℝ) :
    let M := max a (max b (max c (max d (max e (max g h)))))
    a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M ∧ e ≤ M ∧ g ≤ M ∧ h ≤ M := by
  intro M
  have l : ∀ p q : ℝ, p ≤ max p q := le_max_left
  have r : ∀ p q r : ℝ, r ≤ q → r ≤ max p q := fun p q r h => le_trans h (le_max_right _ _)
  exact ⟨l _ _, r _ _ _ (l _ _), r _ _ _ (r _ _ _ (l _ _)), r _ _ _ (r _ _ _ (r _ _ _ (l _ _))),
    r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (l _ _)))),
    r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (l _ _))))),
    r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (le_max_right _ _)))))⟩

lemma between {Lc Ld Le Uc Ud Ue Q : ℝ} (LUc : Lc ≤ Uc) (LUd : Ld ≤ Ud) (LUe : Le ≤ Ue)
    (sL : Lc + Ld + Le ≤ Q) (sU : Q ≤ Uc + Ud + Ue) :
    ∃ xc xd xe : ℝ, Lc ≤ xc ∧ xc ≤ Uc ∧ Ld ≤ xd ∧ xd ≤ Ud ∧ Le ≤ xe ∧ xe ≤ Ue ∧
      xc + xd + xe = Q := by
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
  exact ⟨_, _, _, (bnd _ _ LUc).1, (bnd _ _ LUc).2, (bnd _ _ LUd).1, (bnd _ _ LUd).2,
    (bnd _ _ LUe).1, (bnd _ _ LUe).2, by linear_combination hlm⟩

lemma spread {ya yb yc za zb zc ma mb mc V : ℝ} (za1 : ya ≤ za) (zb1 : yb ≤ zb) (zc1 : yc ≤ zc)
    (ya1 : ya < ma) (yb1 : yb < mb) (yc1 : yc < mc) (za2 : za ≤ ma) (zb2 : zb ≤ mb) (zc2 : zc ≤ mc)
    (Z : za + zb + zc < V) (M : V ≤ ma + mb + mc) :
    ∃ ua ub uc : ℝ, ya < ua ∧ yb < ub ∧ yc < uc ∧ ua ≤ ma ∧ ub ≤ mb ∧ uc ≤ mc ∧
      za ≤ ua ∧ zb ≤ ub ∧ zc ≤ uc ∧ ua + ub + uc = V := by
  have D : 0 < (ma - za) + (mb - zb) + (mc - zc) := by linarith
  set t := (V - za - zb - zc) / ((ma - za) + (mb - zb) + (mc - zc)) with ht
  have t0 : 0 < t := div_pos (by linarith) D
  have t1 : t ≤ 1 := by rw [ht, div_le_one D]; linarith
  have tD : t * ((ma - za) + (mb - zb) + (mc - zc)) = V - za - zb - zc := by rw [ht]; field_simp
  have one : ∀ y z m : ℝ, y ≤ z → y < m → z ≤ m →
      y < z + t * (m - z) ∧ z + t * (m - z) ≤ m ∧ z ≤ z + t * (m - z) := by
    intro y z m yz ym zm
    have p := mul_nonneg t0.le (sub_nonneg.2 zm)
    have q := mul_le_of_le_one_left (sub_nonneg.2 zm) t1
    refine ⟨?_, by linarith, by linarith⟩
    rcases yz.lt_or_eq with h | h
    · linarith
    · have := mul_pos t0 (show 0 < m - z by linarith)
      linarith
  obtain ⟨a1, a2, a3⟩ := one _ _ _ za1 ya1 za2
  obtain ⟨b1, b2, b3⟩ := one _ _ _ zb1 yb1 zb2
  obtain ⟨c1, c2, c3⟩ := one _ _ _ zc1 yc1 zc2
  exact ⟨_, _, _, a1, b1, c1, a2, b2, c2, a3, b3, c3, by linear_combination tD⟩

lemma point {a b c d e : Fin 5} (n : [a, b, c, d, e].Nodup) (p q r s t : ℝ) :
    ∃ x : Fin 5 → ℝ, x a = p ∧ x b = q ∧ x c = r ∧ x d = s ∧ x e = t := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at n
  obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := n
  refine ⟨fun i => if i = a then p else if i = b then q else if i = c then r else
      if i = d then s else t, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [Ne.symm ab]
  · simp [Ne.symm ac, Ne.symm bc]
  · simp [Ne.symm ad, Ne.symm bd, Ne.symm cd]
  · simp [Ne.symm ae, Ne.symm be, Ne.symm ce, Ne.symm de]


lemma seg_imp (H : Hyp v A) {x : Fin 5 → ℝ} {k q : Fin 5} (hg : k ∉ A.B) (kq : k ≠ q)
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
      have := H6 H hg (Ne.symm hi)
      have := H.fpos k
      linarith

lemma seg_pair (H : Hyp v A) {x : Fin 5 → ℝ} {k q i j : Fin 5} (hg : k ∉ A.B)
    (hx : x ∈ Seg v k q) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : w v i j ≤ x i + x j := by
  have h3 : ∀ k i j : Fin 5, k ≠ i → k ≠ j → i ≠ j → ∃ a b : Fin 5, [k, i, j, a, b].Nodup := by
    decide
  obtain ⟨a, b, n⟩ := h3 k i j (Ne.symm ik) (Ne.symm jk) ij
  have := H3f H hg n
  have := seg_ge hx ik
  have := seg_ge hx jk
  linarith

/-! ### internal stability -/

lemma internalG (H : Hyp v A) (s : Fin 5 → Fin 5) (hs : ∀ k, s k ≠ k)
    {x y : Fin 5 → ℝ} (hx : x ∈ Good v A s) (hy : y ∈ Good v A s) : ¬ Dominates v x y := by
  rintro ⟨S, hS, hle, hgt⟩
  have hlt := sum_lt hS hgt
  rcases hy with hy | ⟨k, hg, hy⟩
  · exact absurd (lt_of_le_of_lt (hy.2 S) hlt) (not_lt.2 hle)
  have hf := H.fpos k
  have kq : k ≠ s k := (hs k).symm
  have xi : x ∈ imputations v := by
    rcases hx with hx | ⟨h, hfh, hx⟩
    · exact hx.1
    · exact seg_imp H hfh (hs h).symm hx
  have yi : y ∈ imputations v := seg_imp H hg kq hy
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
    have := seg_pair H hg hy ab ha hb
    unfold w at this; linarith
  · -- triples
    simp only [sum3 n] at hle hlt
    have ga := hgt a (by simp)
    have gb := hgt b (by simp)
    have gc := hgt c (by simp)
    have n' := n
    simp only [List.nodup_cons, List.mem_cons, not_or] at n'
    obtain ⟨⟨ab, ac, -⟩, ⟨bc, -⟩, -⟩ := n'
    by_cases hk : k = a ∨ k = b ∨ k = c
    · have key : ∀ i j : Fin 5, [k, i, j].Nodup → y i < x i → y j < x j →
          x k + x i + x j ≤ v {k, i, j} → y k + y i + y j < v {k, i, j} → False := by
        intro i j n3 gi gj le lt
        have h5 := H5g H hg n3
        have n3' := n3
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
          and_true, List.nodup_nil] at n3'
        obtain ⟨⟨ki, kj⟩, ij⟩ := n3'
        have xk : ∀ p : Fin 5, p ≠ k → (∀ h, x ∈ Seg v h (s h) → h ∉ A.B → h ≠ p) →
            w v k p ≤ x k + x p := by
          intro p pk hh
          rcases hx with hx | ⟨h, hfh, hx⟩
          · exact core_pair hx (Ne.symm pk)
          · have hk' : h ≠ k := by
              rintro rfl; exact hxk hx
            exact seg_pair H hfh hx (Ne.symm pk) hk'.symm (Ne.symm (hh h hx hfh))
        obtain ⟨t, t0, t1, e1, e2, e3⟩ := hy
        by_cases hi : i = s k
        · rw [← hi] at e2
          have := seg_ge (k := k) (q := s k) (x := y) ⟨t, t0, t1, e1, hi ▸ e2, e3⟩ (Ne.symm kj)
          linarith only [this, e1, e2, h5, lt]
        by_cases hj : j = s k
        · rw [← hj] at e2
          have g := e3 i (Ne.symm ki) hi
          linarith only [g, e1, e2, h5, lt]
        have yi' := e3 i (Ne.symm ki) hi
        have yj' := e3 j (Ne.symm kj) hj
        have two' : w v k i ≤ x k + x i ∨ w v k j ≤ x k + x j := by
          rcases hx with hx' | ⟨h, hfh, hx'⟩
          · exact Or.inl (core_pair hx' ki)
          · have hk' : h ≠ k := by
              rintro rfl; exact hxk hx'
            by_cases hhi : h = i
            · have hhj : j ≠ h := by rw [hhi]; exact Ne.symm ij
              exact Or.inr (seg_pair H hfh hx' kj hk'.symm hhj)
            · exact Or.inl (seg_pair H hfh hx' ki hk'.symm (Ne.symm hhi))
        rcases two' with h | h
        · linarith only [h, gj, yj', h5, le]
        · linarith only [h, gi, yi', h5, le]
      rcases hk with h | h | h
      · subst h
        exact key b c (by simp [*]) gb gc hle (lt_of_lt_of_le hlt hle)
      · subst h
        have e : ({a, k, c} : Finset (Fin 5)) = {k, a, c} := by
          ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
        rw [e] at hle
        exact key a c (by simp [*, Ne.symm ab]) ga gc (by linarith only [hle]) (by linarith only [hlt, hle])
      · subst h
        have e : ({a, b, k} : Finset (Fin 5)) = {k, a, b} := by
          ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
        rw [e] at hle
        exact key a b (by simp [*, Ne.symm ac, Ne.symm bc]) ga gb (by linarith only [hle]) (by linarith only [hlt, hle])
    · rw [not_or, not_or] at hk
      obtain ⟨ka, kb, kc⟩ := hk
      have := seg_ge hy (Ne.symm ka)
      have := seg_ge hy (Ne.symm kb)
      have := seg_ge hy (Ne.symm kc)
      have := (H.good k hg).2 {a, b, c}
      rw [sum3 n] at this
      simp only [apex, if_neg (Ne.symm ka), if_neg (Ne.symm kb), if_neg (Ne.symm kc)] at this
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
      have := VNM.Arm.h1 H rk
      rw [ws (v := v) r k] at this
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
    have h1' := VNM.Arm.h1 H rk.symm
    rw [ws (v := v)] at h1'
    have := VNM.Arm.h1 H rk
    rw [ws (v := v) r k] at this
    linarith
  · rw [xi.1, yi.1] at hlt
    exact lt_irrefl _ hlt

/-! ### external stability -/


lemma cover5 {k a b c d : Fin 5} (n : [k, a, b, c, d].Nodup) (S : Finset (Fin 5)) :
    S = ∅ ∨
    S = {k} ∨
    S = {a} ∨
    S = {b} ∨
    S = {c} ∨
    S = {d} ∨
    S = {k, a} ∨
    S = {k, b} ∨
    S = {k, c} ∨
    S = {k, d} ∨
    S = {a, b} ∨
    S = {a, c} ∨
    S = {a, d} ∨
    S = {b, c} ∨
    S = {b, d} ∨
    S = {c, d} ∨
    S = {k, a, b} ∨
    S = {k, a, c} ∨
    S = {k, a, d} ∨
    S = {k, b, c} ∨
    S = {k, b, d} ∨
    S = {k, c, d} ∨
    S = {a, b, c} ∨
    S = {a, b, d} ∨
    S = {a, c, d} ∨
    S = {b, c, d} ∨
    S = {k, a, b, c} ∨
    S = {k, a, b, d} ∨
    S = {k, a, c, d} ∨
    S = {k, b, c, d} ∨
    S = {a, b, c, d} ∨
    S = {k, a, b, c, d} := by
  have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
      i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
  have key : ∀ T : Finset (Fin 5), (k ∈ S ↔ k ∈ T) → (a ∈ S ↔ a ∈ T) → (b ∈ S ↔ b ∈ T) →
      (c ∈ S ↔ c ∈ T) → (d ∈ S ↔ d ∈ T) → S = T := by
    intro T h1 h2 h3 h4 h5
    ext t
    rcases cs k a b c d n t with h | h | h | h | h <;> rw [h] <;> assumption
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at n
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := n
  by_cases h_k : k ∈ S
  ·
    by_cases h_a : a ∈ S
    ·
      by_cases h_b : b ∈ S
      ·
        by_cases h_c : c ∈ S
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((key _ ?_ ?_ ?_ ?_ ?_))))))))))))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
      ·
        by_cases h_c : c ∈ S
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
    ·
      by_cases h_b : b ∈ S
      ·
        by_cases h_c : c ∈ S
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
      ·
        by_cases h_c : c ∈ S
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
  ·
    by_cases h_a : a ∈ S
    ·
      by_cases h_b : b ∈ S
      ·
        by_cases h_c : c ∈ S
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
      ·
        by_cases h_c : c ∈ S
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
    ·
      by_cases h_b : b ∈ S
      ·
        by_cases h_c : c ∈ S
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
      ·
        by_cases h_c : c ∈ S
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))))))))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_)))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
        ·
          by_cases h_d : d ∈ S
          ·
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ ?_ ?_ ?_ ?_ ?_))))))
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]
          ·
            refine Or.inl (key _ ?_ ?_ ?_ ?_ ?_)
            all_goals simp [h_k, h_a, h_b, h_c, h_d, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
              Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
              Ne.symm n8, Ne.symm n9, Ne.symm n10]

lemma cover_univ {k a b c d : Fin 5} (n : [k, a, b, c, d].Nodup) : ({k, a, b, c, d} : Finset (Fin 5)) = univ := by
  have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
      i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
  refine eq_univ_of_forall (fun p => ?_)
  rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp


set_option maxHeartbeats 1000000 in
lemma armDelta (H : Hyp v A) (s : Fin 5 → Fin 5) {x y : Fin 5 → ℝ} {k a b c d : Fin 5} (hk : k ∈ A.B)
    (ha : A.a k = a) (hb : A.b k = b) (n : [k, a, b, c, d].Nodup)
    (yc : y c = w v k c - s1 v A k) (yd : y d = w v k d - s1 v A k)
    (ykab : y k + y a + y b = v {k, a, b}) (yk1 : y k ≤ s1 v A k) (yk0 : 0 ≤ y k)
    (yb2 : y b ≤ w v k b - s2 v A k) (ya1 : w v k a - s1 v A k ≤ y a) (yb1 : w v k b - s1 v A k ≤ y b)
    (yaD : y a ≤ w v k a - s2 v A k)
    (ys : y k + y a + y b + y c + y d = 1) (y0 : ∀ i, 0 ≤ y i) (xi : x ∈ imputations v)
    (xcase : (x c = w v k c - s1 v A k ∧ x d = w v k d - s1 v A k ∧ x b ≤ w v k b - s2 v A k) ∨
      s1 v A k ≤ x k)
    (S : Finset (Fin 5)) (hS : S.Nonempty) (hle : ∑ i ∈ S, x i ≤ v S) (hi : ∀ i ∈ S, y i < x i) :
    False := by
  have hlt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := sum_lt hS hi
  have B := H.bad k hk
  have Bk2 := B.k2
  have s := sb H hk
  have s1def : s1 v A k = (3 * f v k - s2 v A k) / 2 := rfl
  have s2def : s2 v A k = w v k a + w v k b - v {k, a, b} := by unfold s2; rw [ha, hb]
  have sb1 := s.2.1
  have sb2 := s.2.2
  have f3e := f3 (v := v) n
  have n' := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at n'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := n'
  have k2 : w v a b + s1 v A k ≤ v {k, a, b} := by rw [← ha, ← hb]; exact B.k2
  have c3 := B.k3 c (Ne.symm n3) (by rw [ha]; exact Ne.symm n6) (by rw [hb]; exact Ne.symm n8)
  have d3 := B.k3 d (Ne.symm n4) (by rw [ha]; exact Ne.symm n7) (by rw [hb]; exact Ne.symm n9)
  rw [ha, hb] at c3 d3
  have k3ac : w v a c + 2 * s1 v A k ≤ w v k a + w v k c := c3.1
  have k3bc : w v b c + 2 * s1 v A k ≤ w v k b + w v k c := c3.2
  have k3ad : w v a d + 2 * s1 v A k ≤ w v k a + w v k d := d3.1
  have k3bd : w v b d + 2 * s1 v A k ≤ w v k b + w v k d := d3.2
  have K4 : ∀ i j : Fin 5, [k, i, j].Nodup → i ≠ a ∧ i ≠ b ∨ j ≠ a ∧ j ≠ b →
      v {k, i, j} ≤ w v k i + w v k j - s1 v A k := by
    intro i j m hm
    refine B.k4 i j m (fun e => ?_)
    rw [ha, hb] at e
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at m
    have mi : i ∈ ({k, a, b} : Finset (Fin 5)) := e ▸ by simp
    have mj : j ∈ ({k, a, b} : Finset (Fin 5)) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at mi mj
    rcases hm with ⟨p, q⟩ | ⟨p, q⟩
    · rcases mi with h | h | h
      · exact m.1.1 h.symm
      · exact p h
      · exact q h
    · rcases mj with h | h | h
      · exact m.1.2 h.symm
      · exact p h
      · exact q h
  have k4ac := K4 a c (by simp [*]) (Or.inr ⟨Ne.symm n6, Ne.symm n8⟩)
  have k4ad := K4 a d (by simp [*]) (Or.inr ⟨Ne.symm n7, Ne.symm n9⟩)
  have k4bc := K4 b c (by simp [*]) (Or.inr ⟨Ne.symm n6, Ne.symm n8⟩)
  have k4bd := K4 b d (by simp [*]) (Or.inr ⟨Ne.symm n7, Ne.symm n9⟩)
  have k4cd := K4 c d (by simp [*]) (Or.inl ⟨Ne.symm n6, Ne.symm n8⟩)
  have k5a : w v k a - s2 v A k ≤ m v a := by rw [← ha]; exact B.k5.1
  have k5b : w v k b - s2 v A k ≤ m v b := by rw [← hb]; exact B.k5.2
  have k6 := B.k6 c d (by rw [ha, hb]; exact n)
  rw [ha, hb] at k6
  have k6a := k6.1
  have k6b := k6.2
  have supcd := sup32 H (a := k) (b := a) (c := b) (d := c) (e := d) n
  have supabc := sup32 H (a := a) (b := b) (c := c) (d := k) (e := d) (by simp [*, Ne.symm])
  have supabd := sup32 H (a := a) (b := b) (c := d) (d := k) (e := c) (by simp [*, Ne.symm])
  have ea : v {k, b, c, d} = 1 - m v a := by
    have e : ({k, b, c, d} : Finset (Fin 5)) = univ.erase a := by
      rw [← cover_univ n]
      ext p
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp [*, Ne.symm]
    rw [e]; unfold m; ring
  have eb : v {k, a, c, d} = 1 - m v b := by
    have e : ({k, a, c, d} : Finset (Fin 5)) = univ.erase b := by
      rw [← cover_univ n]
      ext p
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp [*, Ne.symm]
    rw [e]; unfold m; ring
  have ec : v {k, a, b, d} = 1 - m v c := by
    have e : ({k, a, b, d} : Finset (Fin 5)) = univ.erase c := by
      rw [← cover_univ n]
      ext p
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp [*, Ne.symm]
    rw [e]; unfold m; ring
  have ed : v {k, a, b, c} = 1 - m v d := by
    have e : ({k, a, b, c} : Finset (Fin 5)) = univ.erase d := by
      rw [← cover_univ n]
      ext p
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp [*, Ne.symm]
    rw [e]; unfold m; ring
  have ek : v {a, b, c, d} = 1 - m v k := by
    have e : ({a, b, c, d} : Finset (Fin 5)) = univ.erase k := by
      rw [← cover_univ n]
      ext p
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp [*, Ne.symm]
    rw [e]; unfold m; ring
  have mc : ∀ j : Fin 5, j ≠ k → w v k j - s1 v A k ≤ m v j := by
    intro j jk
    have h := h1 H (a := j) (b := k) jk
    rw [ws (v := v) j k] at h
    linarith
  have ymc : y c ≤ m v c := by rw [yc]; exact mc c (Ne.symm n3)
  have ymd : y d ≤ m v d := by rw [yd]; exact mc d (Ne.symm n4)
  have ymk : y k ≤ m v k := yk1.trans B.k1m
  have ymb : y b ≤ m v b := yb2.trans k5b
  have ya2 : y a ≤ w v k a - s2 v A k := yaD
  have yka : w v k a ≤ y k + y a := by linarith only [ykab, yb2, s2def]
  have ykb : w v k b ≤ y k + y b := by linarith only [ykab, ya2, s2def]
  have yma : y a ≤ m v a := ya2.trans k5a
  unfold w at *
  rcases cover5 n S with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · -- 
    rw [h] at hS; exact not_nonempty_empty hS
  · -- k
    rw [h] at hle hlt hi
    simp only [sum_singleton] at hle hlt
    have low : v {k} ≤ y k := by
      rw [H.zero]; exact y0 k
    linarith only [low, hle, hlt]
  · -- a
    rw [h] at hle hlt hi
    simp only [sum_singleton] at hle hlt
    have low : v {a} ≤ y a := by
      rw [H.zero]; exact y0 a
    linarith only [low, hle, hlt]
  · -- b
    rw [h] at hle hlt hi
    simp only [sum_singleton] at hle hlt
    have low : v {b} ≤ y b := by
      rw [H.zero]; exact y0 b
    linarith only [low, hle, hlt]
  · -- c
    rw [h] at hle hlt hi
    simp only [sum_singleton] at hle hlt
    have low : v {c} ≤ y c := by
      rw [H.zero]; exact y0 c
    linarith only [low, hle, hlt]
  · -- d
    rw [h] at hle hlt hi
    simp only [sum_singleton] at hle hlt
    have low : v {d} ≤ y d := by
      rw [H.zero]; exact y0 d
    linarith only [low, hle, hlt]
  · -- k,a
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a} ≤ y k + y a := by
      linarith only [yka, yb2, s2def]
    linarith only [low, hle, hlt]
  · -- k,b
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, b} ≤ y k + y b := by
      linarith only [ykb, ya2, s2def]
    linarith only [low, hle, hlt]
  · -- k,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    rcases xcase with ⟨xc, xd, xb⟩ | xk
    · linarith only [hi c (by simp), xc, yc]
    · linarith only [hle, hi c (by simp), xk, yc]
  · -- k,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    rcases xcase with ⟨xc, xd, xb⟩ | xk
    · linarith only [hi d (by simp), xd, yd]
    · linarith only [hle, hi d (by simp), xk, yd]
  · -- a,b
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, b} ≤ y a + y b := by
      linarith only [ykab, yk1, k2]
    linarith only [low, hle, hlt]
  · -- a,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, c} ≤ y a + y c := by
      linarith only [ya1, yc, k3ac]
    linarith only [low, hle, hlt]
  · -- a,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, d} ≤ y a + y d := by
      linarith only [ya1, yd, k3ad]
    linarith only [low, hle, hlt]
  · -- b,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {b, c} ≤ y b + y c := by
      linarith only [yb1, yc, k3bc]
    linarith only [low, hle, hlt]
  · -- b,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {b, d} ≤ y b + y d := by
      linarith only [yb1, yd, k3bd]
    linarith only [low, hle, hlt]
  · -- c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {c, d} ≤ y c + y d := by
      linarith only [yc, yd, f3e, s1def, s2def, supcd]
    linarith only [low, hle, hlt]
  · -- k,a,b
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, b} ≤ y k + y a + y b := by
      linarith only [ykab]
    linarith only [low, hle, hlt]
  · -- k,a,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, c} ≤ y k + y a + y c := by
      linarith only [yka, yb2, s2def, yc, k4ac]
    linarith only [low, hle, hlt]
  · -- k,a,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, d} ≤ y k + y a + y d := by
      linarith only [yka, yb2, s2def, yd, k4ad]
    linarith only [low, hle, hlt]
  · -- k,b,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, b, c} ≤ y k + y b + y c := by
      linarith only [ykb, ya2, s2def, yc, k4bc]
    linarith only [low, hle, hlt]
  · -- k,b,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, b, d} ≤ y k + y b + y d := by
      linarith only [ykb, ya2, s2def, yd, k4bd]
    linarith only [low, hle, hlt]
  · -- k,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    rcases xcase with ⟨xc, xd, xb⟩ | xk
    · linarith only [hi c (by simp), xc, yc]
    · linarith only [hle, hi c (by simp), hi d (by simp), xk, yc, yd, k4cd]
  · -- a,b,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, b, c} ≤ y a + y b + y c := by
      linarith only [ys, yk1, yd, supabc]
    linarith only [low, hle, hlt]
  · -- a,b,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, b, d} ≤ y a + y b + y d := by
      linarith only [ys, yk1, yc, supabd]
    linarith only [low, hle, hlt]
  · -- a,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, c, d} ≤ y a + y c + y d := by
      linarith only [ya1, ys, yka, yb2, yc, yd, f3e, s1def, s2def, k6a, ykab]
    linarith only [low, hle, hlt]
  · -- b,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {b, c, d} ≤ y b + y c + y d := by
      linarith only [yb1, yc, yd, f3e, s1def, s2def, k6b]
    linarith only [low, hle, hlt]
  · -- k,a,b,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, b, c} ≤ y k + y a + y b + y c := by
      linarith only [ed, ys, ymd]
    linarith only [low, hle, hlt]
  · -- k,a,b,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, b, d} ≤ y k + y a + y b + y d := by
      linarith only [ec, ys, ymc]
    linarith only [low, hle, hlt]
  · -- k,a,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, c, d} ≤ y k + y a + y c + y d := by
      linarith only [eb, ys, ymb]
    linarith only [low, hle, hlt]
  · -- k,b,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, b, c, d} ≤ y k + y b + y c + y d := by
      linarith only [ea, ys, yma]
    linarith only [low, hle, hlt]
  · -- a,b,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, b, c, d} ≤ y a + y b + y c + y d := by
      linarith only [ek, ys, ymk]
    linarith only [low, hle, hlt]
  · -- k,a,b,c,d
    rw [h] at hle hlt hi
    have euniv := cover_univ n
    rw [euniv, H.one] at hle
    rw [euniv, sum5 n y, ys, xi.1, H.one] at hlt
    exact lt_irrefl _ hlt

set_option maxHeartbeats 1000000 in
lemma armSig (H : Hyp v A) (s : Fin 5 → Fin 5) {x y : Fin 5 → ℝ} {k a b c d : Fin 5} (hk : k ∈ A.B)
    (ha : A.a k = a) (hb : A.b k = b) (n : [k, a, b, c, d].Nodup)
    (yc : y c = w v k c - s1 v A k) (yd : y d = w v k d - s1 v A k)
    (ykab : y k + y a + y b = v {k, a, b}) (yk1 : y k ≤ s1 v A k) (yk0 : 0 ≤ y k)
    (yb2 : y b ≤ w v k b - s2 v A k) (ya1 : w v k a - s1 v A k ≤ y a) (yb1 : w v k b - s1 v A k ≤ y b)
    (yka2 : y a = w v k a - y k) (ykb2 : y b = w v k b - s2 v A k) (ykle : y k ≤ s2 v A k)
    (ys : y k + y a + y b + y c + y d = 1) (y0 : ∀ i, 0 ≤ y i) (xi : x ∈ imputations v)
    (xcase : (x c = w v k c - s1 v A k ∧ x d = w v k d - s1 v A k ∧ x b ≤ w v k b - s2 v A k) ∨
      s1 v A k ≤ x k)
    (S : Finset (Fin 5)) (hS : S.Nonempty) (hle : ∑ i ∈ S, x i ≤ v S) (hi : ∀ i ∈ S, y i < x i) :
    False := by
  have hlt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := sum_lt hS hi
  have B := H.bad k hk
  have Bk2 := B.k2
  have s := sb H hk
  have s1def : s1 v A k = (3 * f v k - s2 v A k) / 2 := rfl
  have s2def : s2 v A k = w v k a + w v k b - v {k, a, b} := by unfold s2; rw [ha, hb]
  have sb1 := s.2.1
  have sb2 := s.2.2
  have f3e := f3 (v := v) n
  have n' := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at n'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := n'
  have k2 : w v a b + s1 v A k ≤ v {k, a, b} := by rw [← ha, ← hb]; exact B.k2
  have c3 := B.k3 c (Ne.symm n3) (by rw [ha]; exact Ne.symm n6) (by rw [hb]; exact Ne.symm n8)
  have d3 := B.k3 d (Ne.symm n4) (by rw [ha]; exact Ne.symm n7) (by rw [hb]; exact Ne.symm n9)
  rw [ha, hb] at c3 d3
  have k3ac : w v a c + 2 * s1 v A k ≤ w v k a + w v k c := c3.1
  have k3bc : w v b c + 2 * s1 v A k ≤ w v k b + w v k c := c3.2
  have k3ad : w v a d + 2 * s1 v A k ≤ w v k a + w v k d := d3.1
  have k3bd : w v b d + 2 * s1 v A k ≤ w v k b + w v k d := d3.2
  have K4 : ∀ i j : Fin 5, [k, i, j].Nodup → i ≠ a ∧ i ≠ b ∨ j ≠ a ∧ j ≠ b →
      v {k, i, j} ≤ w v k i + w v k j - s1 v A k := by
    intro i j m hm
    refine B.k4 i j m (fun e => ?_)
    rw [ha, hb] at e
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at m
    have mi : i ∈ ({k, a, b} : Finset (Fin 5)) := e ▸ by simp
    have mj : j ∈ ({k, a, b} : Finset (Fin 5)) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at mi mj
    rcases hm with ⟨p, q⟩ | ⟨p, q⟩
    · rcases mi with h | h | h
      · exact m.1.1 h.symm
      · exact p h
      · exact q h
    · rcases mj with h | h | h
      · exact m.1.2 h.symm
      · exact p h
      · exact q h
  have k4ac := K4 a c (by simp [*]) (Or.inr ⟨Ne.symm n6, Ne.symm n8⟩)
  have k4ad := K4 a d (by simp [*]) (Or.inr ⟨Ne.symm n7, Ne.symm n9⟩)
  have k4bc := K4 b c (by simp [*]) (Or.inr ⟨Ne.symm n6, Ne.symm n8⟩)
  have k4bd := K4 b d (by simp [*]) (Or.inr ⟨Ne.symm n7, Ne.symm n9⟩)
  have k4cd := K4 c d (by simp [*]) (Or.inl ⟨Ne.symm n6, Ne.symm n8⟩)
  have k5a : w v k a - s2 v A k ≤ m v a := by rw [← ha]; exact B.k5.1
  have k5b : w v k b - s2 v A k ≤ m v b := by rw [← hb]; exact B.k5.2
  have k6 := B.k6 c d (by rw [ha, hb]; exact n)
  rw [ha, hb] at k6
  have k6a := k6.1
  have k6b := k6.2
  have supcd := sup32 H (a := k) (b := a) (c := b) (d := c) (e := d) n
  have supabc := sup32 H (a := a) (b := b) (c := c) (d := k) (e := d) (by simp [*, Ne.symm])
  have supabd := sup32 H (a := a) (b := b) (c := d) (d := k) (e := c) (by simp [*, Ne.symm])
  have ea : v {k, b, c, d} = 1 - m v a := by
    have e : ({k, b, c, d} : Finset (Fin 5)) = univ.erase a := by
      rw [← cover_univ n]
      ext p
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp [*, Ne.symm]
    rw [e]; unfold m; ring
  have eb : v {k, a, c, d} = 1 - m v b := by
    have e : ({k, a, c, d} : Finset (Fin 5)) = univ.erase b := by
      rw [← cover_univ n]
      ext p
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp [*, Ne.symm]
    rw [e]; unfold m; ring
  have ec : v {k, a, b, d} = 1 - m v c := by
    have e : ({k, a, b, d} : Finset (Fin 5)) = univ.erase c := by
      rw [← cover_univ n]
      ext p
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp [*, Ne.symm]
    rw [e]; unfold m; ring
  have ed : v {k, a, b, c} = 1 - m v d := by
    have e : ({k, a, b, c} : Finset (Fin 5)) = univ.erase d := by
      rw [← cover_univ n]
      ext p
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp [*, Ne.symm]
    rw [e]; unfold m; ring
  have ek : v {a, b, c, d} = 1 - m v k := by
    have e : ({a, b, c, d} : Finset (Fin 5)) = univ.erase k := by
      rw [← cover_univ n]
      ext p
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n p with h | h | h | h | h <;> rw [h] <;> simp [*, Ne.symm]
    rw [e]; unfold m; ring
  have mc : ∀ j : Fin 5, j ≠ k → w v k j - s1 v A k ≤ m v j := by
    intro j jk
    have h := h1 H (a := j) (b := k) jk
    rw [ws (v := v) j k] at h
    linarith
  have ymc : y c ≤ m v c := by rw [yc]; exact mc c (Ne.symm n3)
  have ymd : y d ≤ m v d := by rw [yd]; exact mc d (Ne.symm n4)
  have ymk : y k ≤ m v k := yk1.trans B.k1m
  have ymb : y b ≤ m v b := yb2.trans k5b
  have yka : w v k a ≤ y k + y a := by linarith only [yka2]
  have ykb : w v k b - s2 v A k + y k ≤ y k + y b := by linarith only [ykb2]
  have ya2' : w v k a - s2 v A k ≤ y a := by linarith only [yka2, ykle]
  unfold w at *
  rcases cover5 n S with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · -- 
    rw [h] at hS; exact not_nonempty_empty hS
  · -- k
    rw [h] at hle hlt hi
    simp only [sum_singleton] at hle hlt
    have low : v {k} ≤ y k := by
      rw [H.zero]; exact y0 k
    linarith only [low, hle, hlt]
  · -- a
    rw [h] at hle hlt hi
    simp only [sum_singleton] at hle hlt
    have low : v {a} ≤ y a := by
      rw [H.zero]; exact y0 a
    linarith only [low, hle, hlt]
  · -- b
    rw [h] at hle hlt hi
    simp only [sum_singleton] at hle hlt
    have low : v {b} ≤ y b := by
      rw [H.zero]; exact y0 b
    linarith only [low, hle, hlt]
  · -- c
    rw [h] at hle hlt hi
    simp only [sum_singleton] at hle hlt
    have low : v {c} ≤ y c := by
      rw [H.zero]; exact y0 c
    linarith only [low, hle, hlt]
  · -- d
    rw [h] at hle hlt hi
    simp only [sum_singleton] at hle hlt
    have low : v {d} ≤ y d := by
      rw [H.zero]; exact y0 d
    linarith only [low, hle, hlt]
  · -- k,a
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a} ≤ y k + y a := by
      linarith only [yka, yb2, s2def]
    linarith only [low, hle, hlt]
  · -- k,b
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    rcases xcase with ⟨xc, xd, xb⟩ | xk
    · linarith only [hi b (by simp), xb, ykb2]
    · linarith only [hle, hi b (by simp), xk, ykb2, sb1, sb2]
  · -- k,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    rcases xcase with ⟨xc, xd, xb⟩ | xk
    · linarith only [hi c (by simp), xc, yc]
    · linarith only [hle, hi c (by simp), xk, yc]
  · -- k,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    rcases xcase with ⟨xc, xd, xb⟩ | xk
    · linarith only [hi d (by simp), xd, yd]
    · linarith only [hle, hi d (by simp), xk, yd]
  · -- a,b
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, b} ≤ y a + y b := by
      linarith only [ykab, yk1, k2]
    linarith only [low, hle, hlt]
  · -- a,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, c} ≤ y a + y c := by
      linarith only [ya1, yc, k3ac]
    linarith only [low, hle, hlt]
  · -- a,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, d} ≤ y a + y d := by
      linarith only [ya1, yd, k3ad]
    linarith only [low, hle, hlt]
  · -- b,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {b, c} ≤ y b + y c := by
      linarith only [yb1, yc, k3bc]
    linarith only [low, hle, hlt]
  · -- b,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {b, d} ≤ y b + y d := by
      linarith only [yb1, yd, k3bd]
    linarith only [low, hle, hlt]
  · -- c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {c, d} ≤ y c + y d := by
      linarith only [yc, yd, f3e, s1def, s2def, supcd]
    linarith only [low, hle, hlt]
  · -- k,a,b
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, b} ≤ y k + y a + y b := by
      linarith only [ykab]
    linarith only [low, hle, hlt]
  · -- k,a,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, c} ≤ y k + y a + y c := by
      linarith only [yka, yb2, s2def, yc, k4ac]
    linarith only [low, hle, hlt]
  · -- k,a,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, d} ≤ y k + y a + y d := by
      linarith only [yka, yb2, s2def, yd, k4ad]
    linarith only [low, hle, hlt]
  · -- k,b,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    rcases xcase with ⟨xc, xd, xb⟩ | xk
    · linarith only [hi c (by simp), xc, yc]
    · linarith only [hle, hi b (by simp), hi c (by simp), xk, ykb2, yc, sb1, sb2, k4bc]
  · -- k,b,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    rcases xcase with ⟨xc, xd, xb⟩ | xk
    · linarith only [hi d (by simp), xd, yd]
    · linarith only [hle, hi b (by simp), hi d (by simp), xk, ykb2, yd, sb1, sb2, k4bd]
  · -- k,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    rcases xcase with ⟨xc, xd, xb⟩ | xk
    · linarith only [hi c (by simp), xc, yc]
    · linarith only [hle, hi c (by simp), hi d (by simp), xk, yc, yd, k4cd]
  · -- a,b,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, b, c} ≤ y a + y b + y c := by
      linarith only [ys, yk1, yd, supabc]
    linarith only [low, hle, hlt]
  · -- a,b,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, b, d} ≤ y a + y b + y d := by
      linarith only [ys, yk1, yc, supabd]
    linarith only [low, hle, hlt]
  · -- a,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, c, d} ≤ y a + y c + y d := by
      linarith only [ya1, ys, yka, yb2, yc, yd, f3e, s1def, s2def, k6a, ykab]
    linarith only [low, hle, hlt]
  · -- b,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {b, c, d} ≤ y b + y c + y d := by
      linarith only [yb1, yc, yd, f3e, s1def, s2def, k6b]
    linarith only [low, hle, hlt]
  · -- k,a,b,c
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, b, c} ≤ y k + y a + y b + y c := by
      linarith only [ed, ys, ymd]
    linarith only [low, hle, hlt]
  · -- k,a,b,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, b, d} ≤ y k + y a + y b + y d := by
      linarith only [ec, ys, ymc]
    linarith only [low, hle, hlt]
  · -- k,a,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {k, a, c, d} ≤ y k + y a + y c + y d := by
      linarith only [eb, ys, ymb]
    linarith only [low, hle, hlt]
  · -- k,b,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    rcases xcase with ⟨xc, xd, xb⟩ | xk
    · linarith only [hi c (by simp), xc, yc]
    · linarith only [hle, hi b (by simp), hi c (by simp), hi d (by simp), xk, ykb2, yc, yd, f3e,
          s1def, s2def, k5a, ea, sb1, sb2]
  · -- a,b,c,d
    rw [h] at hle hlt hi
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, or_self, not_false_eq_true] at hle hlt
    have low : v {a, b, c, d} ≤ y a + y b + y c + y d := by
      linarith only [ek, ys, ymk]
    linarith only [low, hle, hlt]
  · -- k,a,b,c,d
    rw [h] at hle hlt hi
    have euniv := cover_univ n
    rw [euniv, H.one] at hle
    rw [euniv, sum5 n y, ys, xi.1, H.one] at hlt
    exact lt_irrefl _ hlt


lemma seg_sum {k q : Fin 5} {x : Fin 5 → ℝ} (kq : k ≠ q) (hx : x ∈ Seg v k q) (S : Finset (Fin 5))
    (h : k ∉ S ∨ q ∈ S) : ∑ i ∈ S, apex v k i ≤ ∑ i ∈ S, x i := by
  obtain ⟨t, t0, t1, e1, e2, e3⟩ := hx
  have pt : ∀ i, x i = apex v k i + ((if i = q then t else 0) - (if i = k then t else 0)) := by
    intro i
    by_cases hk : i = k
    · rw [hk, e1]; simp [apex, kq]; ring
    by_cases hq : i = q
    · rw [hq, e2]; simp [apex, kq.symm]
    rw [e3 i hk hq]; simp [apex, hk, hq]
  have e : ∑ i ∈ S, x i = ∑ i ∈ S, apex v k i
      + ((if q ∈ S then t else 0) - (if k ∈ S then t else 0)) := by
    simp only [pt, sum_add_distrib, sum_sub_distrib, sum_ite_eq']
  rw [e]
  rcases h with h | h
  · rw [if_neg h]; split <;> linarith
  · rw [if_pos h]; split <;> linarith

/-- a point of an arm does not dominate a point of a good segment -/
lemma internalS (H : Hyp v A) (s : Fin 5 → Fin 5) {x y : Fin 5 → ℝ} {k h : Fin 5} (hk : k ∈ A.B)
    (hg : h ∉ A.B) (sh : h ≠ s h) (hy : y ∈ Seg v h (s h))
    (xi : x ∈ imputations v) (yi : y ∈ imputations v)
    (xk : x k ≤ s1 v A k) (xge : ∀ j, j ≠ k → w v k j - s1 v A k ≤ x j)
    (S : Finset (Fin 5)) (hS : S.Nonempty) (hle : ∑ i ∈ S, x i ≤ v S) (hi : ∀ i ∈ S, y i < x i) :
    False := by
  have hlt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := sum_lt hS hi
  have hf := H.fpos h
  have hk' : h ≠ k := fun e => hg (e ▸ hk)
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have ap := H.good h hg
  have zk := zz H hk'
  rw [z_good hg, z_bad hk] at zk
  have yk : s1 v A k ≤ y k := by
    have := seg_ge hy (Ne.symm hk')
    linarith
  have kS : k ∉ S := fun m => by linarith [hi k m]
  have xh : f v h ≤ x h := by
    have := xge h hk'
    rw [ws (v := v) k h] at this
    linarith
  by_cases case : h ∉ S ∨ s h ∈ S
  · have a := seg_sum sh hy S case
    have b := ap.2 S
    linarith
  rw [not_or, not_not] at case
  obtain ⟨hS', shS⟩ := case
  have yge : ∀ j, j ≠ h → w v h j - f v h ≤ y j := fun j jh => seg_ge hy jh
  rcases card_cases S with e | ⟨a, e⟩ | ⟨a, b, ab, e⟩ | ⟨a, b, c, n, e⟩ | ⟨r, e⟩ | e
  · rw [e] at hS'; exact notMem_empty _ hS'
  · rw [e, sum_singleton, H.zero] at hle
    linarith [y0 a, hi a (by rw [e]; simp)]
  · rw [e] at hle
    rw [sum_pair ab] at hle
    have key : ∀ j, j ≠ h → j ∈ S → w v h j < x h + x j := fun j jh m => by
      linarith [hi j m, yge j jh]
    rw [e, mem_insert, mem_singleton] at hS'
    rcases hS' with g | g
    · have := key b (by rw [g]; exact ab.symm) (by rw [e]; simp)
      rw [g] at this
      unfold w at this; linarith
    · have := key a (by rw [g]; exact ab) (by rw [e]; simp)
      rw [g] at this
      unfold w at this
      rw [pair_comm] at this; linarith
  · rw [e, sum3 n] at hle
    have key : ∀ i j : Fin 5, [h, i, j].Nodup → i ∈ S → j ∈ S → v {h, i, j} < x h + x i + x j := by
      intro i j n3 mi mj
      have h5 := H5g H hg n3
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at n3
      obtain ⟨⟨hi', hj'⟩, -⟩ := n3
      linarith [hi i mi, hi j mj, yge i (Ne.symm hi'), yge j (Ne.symm hj')]
    have n' := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n'
    obtain ⟨⟨ab, ac⟩, bc⟩ := n'
    rw [e] at hS'
    simp only [mem_insert, mem_singleton] at hS'
    rcases hS' with g | g | g
    · have := key b c (by rw [g]; exact n) (by rw [e]; simp) (by rw [e]; simp)
      rw [g] at this; linarith
    · have := key a c (by rw [g]; simp [*, Ne.symm]) (by rw [e]; simp) (by rw [e]; simp)
      rw [g] at this
      have p : ({b, a, c} : Finset (Fin 5)) = {a, b, c} := by
        ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
      rw [p] at this; linarith
    · have := key a b (by rw [g]; simp [*, Ne.symm]) (by rw [e]; simp) (by rw [e]; simp)
      rw [g] at this
      have p : ({c, a, b} : Finset (Fin 5)) = {a, b, c} := by
        ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
      rw [p] at this; linarith
  · have rk : r = k := by
      by_contra rk
      exact kS (by rw [e]; exact mem_erase.2 ⟨Ne.symm rk, mem_univ _⟩)
    have shk : s h = k := by
      have : s h = r := by
        by_contra c
        exact shS (by rw [e]; exact mem_erase.2 ⟨c, mem_univ _⟩)
      rw [this, rk]
    obtain ⟨a, b, c, n⟩ := three_more h k hk'
    have n' := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n'
    obtain ⟨⟨-, ha, hb, hc⟩, ⟨ka, kb, kc⟩, ⟨ab, ac⟩, bc⟩ := n'
    have mem : ∀ j, j ≠ k → j ∈ S := fun j jk => by
      rw [e, rk]; exact mem_erase.2 ⟨jk, mem_univ _⟩
    have ga := hi a (mem a (Ne.symm ka))
    have gb := hi b (mem b (Ne.symm kb))
    have gc := hi c (mem c (Ne.symm kc))
    have sx := sum5 n x
    rw [xi.1, H.one] at sx
    have tot := Finset.sum_erase_add univ x (mem_univ k)
    rw [xi.1, H.one] at tot
    rw [e, rk] at hle
    have mr : v (univ.erase k) = 1 - m v k := by unfold m; ring
    have f3e := f3 (v := v) n
    have g1 := h1 H (a := k) (b := h) (Ne.symm hk')
    rw [ws (v := v) k h] at g1
    linarith [yge a (Ne.symm ha), yge b (Ne.symm hb), yge c (Ne.symm hc)]
  · exact kS (by rw [e]; exact mem_univ _)


/-! ### external stability -/

lemma E1 (H : Hyp v A) (s : Fin 5 → Fin 5) (hs : ∀ k, s k ≠ k)
    {y : Fin 5 → ℝ} (yi : y ∈ imputations v) (hy : y ∉ K v A s) {k : Fin 5} (hg : k ∉ A.B) (hk : y k < f v k) :
    ∃ x ∈ K v A s, Dominates v x y := by
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have hf : 0 < f v k := lt_of_le_of_lt (y0 k) hk
  have kq : k ≠ s k := (hs k).symm
  obtain ⟨a, b, c, n⟩ := three_more k (s k) kq
  have n' := n
  simp only [List.nodup_cons, List.mem_cons, not_or] at n'
  obtain ⟨⟨-, ka, kb, kc, -⟩, ⟨qa, qb, qc, -⟩, -⟩ := n'
  -- points of the segment
  set pt : ℝ → Fin 5 → ℝ := fun t i =>
    if i = k then f v k - t else if i = s k then w v k (s k) - f v k + t else w v k i - f v k
    with hpt
  have mem : ∀ t, 0 ≤ t → t ≤ f v k → pt t ∈ K v A s := by
    intro t t0 t1
    refine Or.inl (Or.inr ⟨k, hg, t, t0, t1, by simp [hpt], by simp [hpt, kq.symm], fun j j1 j2 => ?_⟩)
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

set_option maxHeartbeats 4000000 in


set_option maxHeartbeats 4000000 in
lemma E2 (H : Hyp v A) (s : Fin 5 → Fin 5) {y : Fin 5 → ℝ} (yi : y ∈ imputations v)
    (hk : ∀ k, z v A k ≤ y k) {a b : Fin 5} (ab : a ≠ b) (hv : y a + y b < w v a b) :
    ∃ x ∈ K v A s, Dominates v x y := by
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have ya : y a < m v a := by linarith [h1 H ab, fz H b, hk b]
  have yb : y b < m v b := by
    have := h1 H (Ne.symm ab)
    rw [ws (v := v) b a] at this
    linarith [fz H a, hk a]
  have mm := L3m H ab
  obtain ⟨c, d, e, n⟩ := three_more a b ab
  obtain ⟨xa, xb, sab, xa1, xb1, xa2, xb2⟩ : ∃ xa xb : ℝ, xa + xb = w v a b ∧ y a < xa ∧
      y b < xb ∧ xa ≤ m v a ∧ xb ≤ m v b := by
    have D0 : 0 < (m v a - y a) + (m v b - y b) := by linarith
    set l := (w v a b - y a - y b) / ((m v a - y a) + (m v b - y b)) with hl
    have l0 : 0 < l := div_pos (by linarith) D0
    have l1 : l ≤ 1 := by rw [hl, div_le_one D0]; linarith
    have lD : l * ((m v a - y a) + (m v b - y b)) = w v a b - y a - y b := by rw [hl]; field_simp
    refine ⟨y a + l * (m v a - y a), y b + l * (m v b - y b), by linear_combination lD, ?_, ?_,
      ?_, ?_⟩
    · have := mul_pos l0 (sub_pos.2 ya); linarith
    · have := mul_pos l0 (sub_pos.2 yb); linarith
    · have := mul_le_of_le_one_left (sub_pos.2 ya).le l1; linarith
    · have := mul_le_of_le_one_left (sub_pos.2 yb).le l1; linarith
  have fa : z v A a ≤ xa := le_trans (hk a) xa1.le
  have fb : z v A b ≤ xb := le_trans (hk b) xb1.le
  have ab : a ≠ b := by
    intro h; rw [h] at n; simp at n
  have ba : b ≠ a := Ne.symm ab
  have ac : a ≠ c := by
    intro h; rw [h] at n; simp at n
  have ca : c ≠ a := Ne.symm ac
  have ad : a ≠ d := by
    intro h; rw [h] at n; simp at n
  have da : d ≠ a := Ne.symm ad
  have ae : a ≠ e := by
    intro h; rw [h] at n; simp at n
  have ea : e ≠ a := Ne.symm ae
  have bc : b ≠ c := by
    intro h; rw [h] at n; simp at n
  have cb : c ≠ b := Ne.symm bc
  have bd : b ≠ d := by
    intro h; rw [h] at n; simp at n
  have db : d ≠ b := Ne.symm bd
  have be : b ≠ e := by
    intro h; rw [h] at n; simp at n
  have eb : e ≠ b := Ne.symm be
  have cd : c ≠ d := by
    intro h; rw [h] at n; simp at n
  have dc : d ≠ c := Ne.symm cd
  have ce : c ≠ e := by
    intro h; rw [h] at n; simp at n
  have ec : e ≠ c := Ne.symm ce
  have de : d ≠ e := by
    intro h; rw [h] at n; simp at n
  have ed : e ≠ d := Ne.symm de
  have sba : w v b a = w v a b := ws _ _
  have sca : w v c a = w v a c := ws _ _
  have sda : w v d a = w v a d := ws _ _
  have sea : w v e a = w v a e := ws _ _
  have scb : w v c b = w v b c := ws _ _
  have sdb : w v d b = w v b d := ws _ _
  have seb : w v e b = w v b e := ws _ _
  have sdc : w v d c = w v c d := ws _ _
  have sec : w v e c = w v c e := ws _ _
  have sed : w v e d = w v d e := ws _ _
  have F7 : 0 ≤ w v c d := by
    have h := w0 H c d
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F9 : 0 ≤ w v d e := by
    have h := w0 H d e
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F10 : 3*f v a + 1 = w v a b + w v a c + w v a d + w v a e := by
    have h := f3 (v := v) (k := a) (a := b) (b := c) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F12 : f v a ≤ z v A a := by
    have h := fz H a
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F15 : z v A a ≤ w v a c := by
    have h := zw H (k := a) (j := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F16 : z v A a ≤ w v a d := by
    have h := zw H (k := a) (j := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F17 : z v A a ≤ w v a e := by
    have h := zw H (k := a) (j := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F21 : v {a, b, c} ≤ w v a b + w v a c - 3*f v a + 2*z v A a := by
    have h := one H (k := a) (a := b) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F22 : v {a, b, d} ≤ w v a b + w v a d - 3*f v a + 2*z v A a := by
    have h := one H (k := a) (a := b) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F23 : v {a, b, e} ≤ w v a b + w v a e - 3*f v a + 2*z v A a := by
    have h := one H (k := a) (a := b) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F24 : v {a, c, d} ≤ w v a c + w v a d - 3*f v a + 2*z v A a := by
    have h := one H (k := a) (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F25 : v {a, c, e} ≤ w v a c + w v a e - 3*f v a + 2*z v A a := by
    have h := one H (k := a) (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F26 : v {a, d, e} ≤ w v a d + w v a e - 3*f v a + 2*z v A a := by
    have h := one H (k := a) (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F27 : v {a, b, c} + v {a, b, d} ≤ w v a b + w v a c + w v a b + w v a d - 3*f v a + z v A a := by
    have h := two H (k := a) (a := b) (b := c) (c := b) (d := d) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np cb cd))
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F28 : v {a, b, c} + v {a, b, e} ≤ w v a b + w v a c + w v a b + w v a e - 3*f v a + z v A a := by
    have h := two H (k := a) (a := b) (b := c) (c := b) (d := e) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np cb ce))
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F31 : v {a, b, c} + v {a, d, e} ≤ w v a b + w v a c + w v a d + w v a e - 3*f v a + z v A a := by
    have h := two H (k := a) (a := b) (b := c) (c := d) (d := e) (by simp [*]) (by simp [*]) (np bd be)
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F32 : v {a, b, d} + v {a, b, e} ≤ w v a b + w v a d + w v a b + w v a e - 3*f v a + z v A a := by
    have h := two H (k := a) (a := b) (b := d) (c := b) (d := e) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np db de))
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F34 : v {a, b, d} + v {a, c, e} ≤ w v a b + w v a d + w v a c + w v a e - 3*f v a + z v A a := by
    have h := two H (k := a) (a := b) (b := d) (c := c) (d := e) (by simp [*]) (by simp [*]) (np bc be)
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F36 : v {a, b, e} + v {a, c, d} ≤ w v a b + w v a e + w v a c + w v a d - 3*f v a + z v A a := by
    have h := two H (k := a) (a := b) (b := e) (c := c) (d := d) (by simp [*]) (by simp [*]) (np bc bd)
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F61 : v {a, c, d} + v {a, c, e} + v {a, d, e} ≤ w v a c + w v a d + w v a c + w v a e + w v a d + w v a e - 3*f v a := by
    have h := three H (k := a) (a := c) (b := d) (c := c) (d := e) (e := d) (g := e) (by simp [*]) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np dc de)) (np cd ce) (np cd ce)
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F62 : 3*f v b + 1 = w v a b + w v b c + w v b d + w v b e := by
    have h := f3 (v := v) (k := b) (a := a) (b := c) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F64 : f v b ≤ z v A b := by
    have h := fz H b
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F67 : z v A b ≤ w v b c := by
    have h := zw H (k := b) (j := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F68 : z v A b ≤ w v b d := by
    have h := zw H (k := b) (j := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F69 : z v A b ≤ w v b e := by
    have h := zw H (k := b) (j := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F73 : v {a, b, c} ≤ w v a b + w v b c - 3*f v b + 2*z v A b := by
    have h := one H (k := b) (a := a) (b := c) (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F74 : v {a, b, d} ≤ w v a b + w v b d - 3*f v b + 2*z v A b := by
    have h := one H (k := b) (a := a) (b := d) (by simp [*])
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F75 : v {a, b, e} ≤ w v a b + w v b e - 3*f v b + 2*z v A b := by
    have h := one H (k := b) (a := a) (b := e) (by simp [*])
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F76 : v {b, c, d} ≤ w v b c + w v b d - 3*f v b + 2*z v A b := by
    have h := one H (k := b) (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F77 : v {b, c, e} ≤ w v b c + w v b e - 3*f v b + 2*z v A b := by
    have h := one H (k := b) (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F78 : v {b, d, e} ≤ w v b d + w v b e - 3*f v b + 2*z v A b := by
    have h := one H (k := b) (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F79 : v {a, b, c} + v {a, b, d} ≤ w v a b + w v b c + w v a b + w v b d - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := c) (c := a) (d := d) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np ca cd))
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F80 : v {a, b, c} + v {a, b, e} ≤ w v a b + w v b c + w v a b + w v b e - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := c) (c := a) (d := e) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np ca ce))
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F83 : v {a, b, c} + v {b, d, e} ≤ w v a b + w v b c + w v b d + w v b e - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := c) (c := d) (d := e) (by simp [*]) (by simp [*]) (np ad ae)
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F84 : v {a, b, d} + v {a, b, e} ≤ w v a b + w v b d + w v a b + w v b e - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := d) (c := a) (d := e) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np da de))
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F86 : v {a, b, d} + v {b, c, e} ≤ w v a b + w v b d + w v b c + w v b e - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := d) (c := c) (d := e) (by simp [*]) (by simp [*]) (np ac ae)
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F88 : v {a, b, e} + v {b, c, d} ≤ w v a b + w v b e + w v b c + w v b d - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := e) (c := c) (d := d) (by simp [*]) (by simp [*]) (np ac ad)
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F91 : v {b, c, d} + v {b, c, e} ≤ w v b c + w v b d + w v b c + w v b e - 3*f v b + z v A b := by
    have h := two H (k := b) (a := c) (b := d) (c := c) (d := e) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np dc de))
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F94 : v {a, b, c} + v {a, b, d} + v {a, b, e} ≤ w v a b + w v b c + w v a b + w v b d + w v a b + w v b e - 3*f v b := by
    have h := three H (k := b) (a := a) (b := c) (c := a) (d := d) (e := a) (g := e) (by simp [*]) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np ca cd)) (by rw [pair_comm]; exact (np ca ce)) (by rw [pair_comm]; exact (np da de))
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F114 : 3*f v c + 1 = w v a c + w v b c + w v c d + w v c e := by
    have h := f3 (v := v) (k := c) (a := a) (b := b) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F115 : 0 ≤ f v c := by
    have h := (H.fpos c).le
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F116 : f v c ≤ z v A c := by
    have h := fz H c
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F122 : w v a b + w v d e + z v A c ≤ 1 := by
    have h := K7z H (k := c) (p := a) (q := b) (r := d) (t := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F123 : w v a d + w v b e + z v A c ≤ 1 := by
    have h := K7z H (k := c) (p := a) (q := d) (r := b) (t := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F138 : v {a, c, d} + v {b, c, e} ≤ w v a c + w v c d + w v b c + w v c e - 3*f v c + z v A c := by
    have h := two H (k := c) (a := a) (b := d) (c := b) (d := e) (by simp [*]) (by simp [*]) (np ab ae)
    try rw [show ({c, a, d} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({c, b, e} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F140 : v {a, c, e} + v {b, c, d} ≤ w v a c + w v c e + w v b c + w v c d - 3*f v c + z v A c := by
    have h := two H (k := c) (a := a) (b := e) (c := b) (d := d) (by simp [*]) (by simp [*]) (np ab ad)
    try rw [show ({c, a, e} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({c, b, d} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F166 : 3*f v d + 1 = w v a d + w v b d + w v c d + w v d e := by
    have h := f3 (v := v) (k := d) (a := a) (b := b) (c := c) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F168 : f v d ≤ z v A d := by
    have h := fz H d
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F176 : w v a e + w v b c + z v A d ≤ 1 := by
    have h := K7z H (k := d) (p := a) (q := e) (r := b) (t := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F181 : v {b, d, e} ≤ w v b d + w v d e - 3*f v d + 2*z v A d := by
    have h := one H (k := d) (a := b) (b := e) (by simp [*])
    try rw [show ({d, b, e} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F190 : v {a, c, d} + v {b, d, e} ≤ w v a d + w v c d + w v b d + w v d e - 3*f v d + z v A d := by
    have h := two H (k := d) (a := a) (b := c) (c := b) (d := e) (by simp [*]) (by simp [*]) (np ab ae)
    try rw [show ({d, a, c} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({d, b, e} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F192 : v {a, d, e} + v {b, c, d} ≤ w v a d + w v d e + w v b d + w v c d - 3*f v d + z v A d := by
    have h := two H (k := d) (a := a) (b := e) (c := b) (d := c) (by simp [*]) (by simp [*]) (np ab ac)
    try rw [show ({d, a, e} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({d, b, c} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F218 : 3*f v e + 1 = w v a e + w v b e + w v c e + w v d e := by
    have h := f3 (v := v) (k := e) (a := a) (b := b) (c := c) (d := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F219 : 0 ≤ f v e := by
    have h := (H.fpos e).le
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F220 : f v e ≤ z v A e := by
    have h := fz H e
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F227 : w v a c + w v b d + z v A e ≤ 1 := by
    have h := K7z H (k := e) (p := a) (q := c) (r := b) (t := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F231 : v {a, d, e} ≤ w v a e + w v d e - 3*f v e + 2*z v A e := by
    have h := one H (k := e) (a := a) (b := d) (by simp [*])
    try rw [show ({e, a, d} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F233 : v {b, d, e} ≤ w v b e + w v d e - 3*f v e + 2*z v A e := by
    have h := one H (k := e) (a := b) (b := d) (by simp [*])
    try rw [show ({e, b, d} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F242 : v {a, c, e} + v {b, d, e} ≤ w v a e + w v c e + w v b e + w v d e - 3*f v e + z v A e := by
    have h := two H (k := e) (a := a) (b := c) (c := b) (d := d) (by simp [*]) (by simp [*]) (np ab ad)
    try rw [show ({e, a, c} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({e, b, d} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F244 : v {a, d, e} + v {b, c, e} ≤ w v a e + w v d e + w v b e + w v c e - 3*f v e + z v A e := by
    have h := two H (k := e) (a := a) (b := d) (c := b) (d := c) (by simp [*]) (by simp [*]) (np ab ac)
    try rw [show ({e, a, d} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({e, b, c} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F272 : z v A a + z v A d ≤ w v a d := by
    have h := zz H (a := a) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F273 : z v A a + z v A e ≤ w v a e := by
    have h := zz H (a := a) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F275 : z v A b + z v A d ≤ w v b d := by
    have h := zz H (a := b) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F276 : z v A b + z v A e ≤ w v b e := by
    have h := zz H (a := b) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F277 : z v A c + z v A d ≤ w v c d := by
    have h := zz H (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F278 : z v A c + z v A e ≤ w v c e := by
    have h := zz H (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F279 : z v A d + z v A e ≤ w v d e := by
    have h := zz H (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F282 : v {a, b, c} ≤ m v c + w v a b := by
    have h := alpha H (a := c) (b := a) (c := b) (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F283 : v {a, b, c} + w v d e ≤ 1 := by
    have h := sup32 H (a := a) (b := b) (c := c) (d := d) (e := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F286 : v {a, b, d} ≤ m v d + w v a b := by
    have h := alpha H (a := d) (b := a) (c := b) (by simp [*])
    try rw [show ({d, a, b} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F287 : v {a, b, d} + w v c e ≤ 1 := by
    have h := sup32 H (a := a) (b := b) (c := d) (d := c) (e := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F290 : v {a, b, e} ≤ m v e + w v a b := by
    have h := alpha H (a := e) (b := a) (c := b) (by simp [*])
    try rw [show ({e, a, b} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F291 : v {a, b, e} + w v c d ≤ 1 := by
    have h := sup32 H (a := a) (b := b) (c := e) (d := c) (e := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F293 : v {a, c, d} ≤ m v c + w v a d := by
    have h := alpha H (a := c) (b := a) (c := d) (by simp [*])
    try rw [show ({c, a, d} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F294 : v {a, c, d} ≤ m v d + w v a c := by
    have h := alpha H (a := d) (b := a) (c := c) (by simp [*])
    try rw [show ({d, a, c} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F295 : v {a, c, d} + w v b e ≤ 1 := by
    have h := sup32 H (a := a) (b := c) (c := d) (d := b) (e := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F297 : v {a, c, e} ≤ m v c + w v a e := by
    have h := alpha H (a := c) (b := a) (c := e) (by simp [*])
    try rw [show ({c, a, e} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F298 : v {a, c, e} ≤ m v e + w v a c := by
    have h := alpha H (a := e) (b := a) (c := c) (by simp [*])
    try rw [show ({e, a, c} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F299 : v {a, c, e} + w v b d ≤ 1 := by
    have h := sup32 H (a := a) (b := c) (c := e) (d := b) (e := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F301 : v {a, d, e} ≤ m v d + w v a e := by
    have h := alpha H (a := d) (b := a) (c := e) (by simp [*])
    try rw [show ({d, a, e} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F302 : v {a, d, e} ≤ m v e + w v a d := by
    have h := alpha H (a := e) (b := a) (c := d) (by simp [*])
    try rw [show ({e, a, d} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F303 : v {a, d, e} + w v b c ≤ 1 := by
    have h := sup32 H (a := a) (b := d) (c := e) (d := b) (e := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F305 : v {b, c, d} ≤ m v c + w v b d := by
    have h := alpha H (a := c) (b := b) (c := d) (by simp [*])
    try rw [show ({c, b, d} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F306 : v {b, c, d} ≤ m v d + w v b c := by
    have h := alpha H (a := d) (b := b) (c := c) (by simp [*])
    try rw [show ({d, b, c} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F307 : v {b, c, d} + w v a e ≤ 1 := by
    have h := sup32 H (a := b) (b := c) (c := d) (d := a) (e := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F309 : v {b, c, e} ≤ m v c + w v b e := by
    have h := alpha H (a := c) (b := b) (c := e) (by simp [*])
    try rw [show ({c, b, e} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F310 : v {b, c, e} ≤ m v e + w v b c := by
    have h := alpha H (a := e) (b := b) (c := c) (by simp [*])
    try rw [show ({e, b, c} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F311 : v {b, c, e} + w v a d ≤ 1 := by
    have h := sup32 H (a := b) (b := c) (c := e) (d := a) (e := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F313 : v {b, d, e} ≤ m v d + w v b e := by
    have h := alpha H (a := d) (b := b) (c := e) (by simp [*])
    try rw [show ({d, b, e} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F314 : v {b, d, e} ≤ m v e + w v b d := by
    have h := alpha H (a := e) (b := b) (c := d) (by simp [*])
    try rw [show ({e, b, d} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F315 : v {b, d, e} + w v a c ≤ 1 := by
    have h := sup32 H (a := b) (b := d) (c := e) (d := a) (e := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F326 : 1 ≤ w v a b + m v c + m v d + m v e := by
    have h := H.h2 a b c d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F327 : w v c d + w v c e + w v d e + 2*w v a b ≤ 2 := by
    have h := L3T H (a := a) (b := b) (i := c) (j := d) (k := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F329 : w v a c ≤ m v c + f v a := by
    have h := h1 H (a := c) (b := a) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F337 : w v a d ≤ m v d + f v a := by
    have h := h1 H (a := d) (b := a) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F343 : w v b c + w v b e + w v c e + 2*w v a d ≤ 2 := by
    have h := L3T H (a := a) (b := d) (i := b) (j := c) (k := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F345 : w v a e ≤ m v e + f v a := by
    have h := h1 H (a := e) (b := a) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F353 : w v b c ≤ m v c + f v b := by
    have h := h1 H (a := c) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F359 : w v a d + w v a e + w v d e + 2*w v b c ≤ 2 := by
    have h := L3T H (a := b) (b := c) (i := a) (j := d) (k := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F361 : w v b d ≤ m v d + f v b := by
    have h := h1 H (a := d) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F364 : w v b d + w v a e ≤ 1 := by
    have h := two_le H (a := b) (b := d) (c := a) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F369 : w v b e ≤ m v e + f v b := by
    have h := h1 H (a := e) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F371 : w v b e + w v a c ≤ 1 := by
    have h := two_le H (a := b) (b := e) (c := a) (d := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F372 : w v b e + w v a d ≤ 1 := by
    have h := two_le H (a := b) (b := e) (c := a) (d := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F376 : w v c d ≤ m v c + f v d := by
    have h := h1 H (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F377 : w v c d ≤ m v d + f v c := by
    have h := h1 H (a := d) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F378 : w v c d ≤ m v c + m v d := by
    have h := L3m H (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F379 : w v c d + w v a b ≤ 1 := by
    have h := two_le H (a := c) (b := d) (c := a) (d := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F383 : w v a b + w v a e + w v b e + 2*w v c d ≤ 2 := by
    have h := L3T H (a := c) (b := d) (i := a) (j := b) (k := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F384 : w v c e ≤ m v c + f v e := by
    have h := h1 H (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F385 : w v c e ≤ m v e + f v c := by
    have h := h1 H (a := e) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F391 : w v a b + w v a d + w v b d + 2*w v c e ≤ 2 := by
    have h := L3T H (a := c) (b := e) (i := a) (j := b) (k := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F392 : w v d e ≤ m v d + f v e := by
    have h := h1 H (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F393 : w v d e ≤ m v e + f v d := by
    have h := h1 H (a := e) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F399 : w v a b + w v a c + w v b c + 2*w v d e ≤ 2 := by
    have h := L3T H (a := d) (b := e) (i := a) (j := b) (k := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F400 : w v b c + w v a e + w v a d ≤ 1 + f v a := by
    have h := H.h3 a d e b c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F403 : w v b d + w v a c + w v a e ≤ 1 + f v a := by
    have h := H.h3 a e c b d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F404 : w v b e + w v a d + w v a c ≤ 1 + f v a := by
    have h := H.h3 a c d b e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F405 : w v b e + w v a c + w v a d ≤ 1 + f v a := by
    have h := H.h3 a d c b e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F407 : w v c d + w v a b + w v a e ≤ 1 + f v a := by
    have h := H.h3 a e b c d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F408 : w v c e + w v a d + w v a b ≤ 1 + f v a := by
    have h := H.h3 a b d c e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F409 : w v c e + w v a b + w v a d ≤ 1 + f v a := by
    have h := H.h3 a d b c e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F411 : w v d e + w v a b + w v a c ≤ 1 + f v a := by
    have h := H.h3 a c b d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F412 : w v a c + w v b e + w v b d ≤ 1 + f v b := by
    have h := H.h3 b d e a c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F414 : w v a d + w v b e + w v b c ≤ 1 + f v b := by
    have h := H.h3 b c e a d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F415 : w v a d + w v b c + w v b e ≤ 1 + f v b := by
    have h := H.h3 b e c a d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F417 : w v a e + w v b c + w v b d ≤ 1 + f v b := by
    have h := H.h3 b d c a e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F419 : w v c d + w v a b + w v b e ≤ 1 + f v b := by
    have h := H.h3 b e a c d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F421 : w v c e + w v a b + w v b d ≤ 1 + f v b := by
    have h := H.h3 b d a c e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F423 : w v d e + w v a b + w v b c ≤ 1 + f v b := by
    have h := H.h3 b c a d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F425 : w v a b + w v c d + w v c e ≤ 1 + f v c := by
    have h := H.h3 c e d a b (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F429 : w v a e + w v b c + w v c d ≤ 1 + f v c := by
    have h := H.h3 c d b a e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F433 : w v b e + w v a c + w v c d ≤ 1 + f v c := by
    have h := H.h3 c d a b e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F437 : w v a b + w v c d + w v d e ≤ 1 + f v d := by
    have h := H.h3 d e c a b (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F439 : w v a c + w v b d + w v d e ≤ 1 + f v d := by
    have h := H.h3 d e b a c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F445 : w v b e + w v a d + w v c d ≤ 1 + f v d := by
    have h := H.h3 d c a b e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F449 : w v a b + w v c e + w v d e ≤ 1 + f v e := by
    have h := H.h3 e d c a b (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F451 : w v a c + w v b e + w v d e ≤ 1 + f v e := by
    have h := H.h3 e d b a c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F453 : w v a d + w v b e + w v c e ≤ 1 + f v e := by
    have h := H.h3 e c b a d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F457 : w v b d + w v a e + w v c e ≤ 1 + f v e := by
    have h := H.h3 e c a b d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F460 : v {a, b, c} + w v a d + w v b e ≤ 1 + w v a b := by
    have h := H.c1 a b c d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F462 : v {a, b, c} + w v b d + w v a e ≤ 1 + w v a b := by
    have h := H.c1 b a c d e (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F466 : v {a, b, d} + w v a c + w v b e ≤ 1 + w v a b := by
    have h := H.c1 a b d c e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F468 : v {a, b, d} + w v b c + w v a e ≤ 1 + w v a b := by
    have h := H.c1 b a d c e (by simp [*])
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F472 : v {a, b, e} + w v a c + w v b d ≤ 1 + w v a b := by
    have h := H.c1 a b e c d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F474 : v {a, b, e} + w v b c + w v a d ≤ 1 + w v a b := by
    have h := H.c1 b a e c d (by simp [*])
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F478 : v {a, c, d} + w v a b + w v c e ≤ 1 + w v a c := by
    have h := H.c1 a c d b e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F479 : v {a, c, d} + w v a b + w v d e ≤ 1 + w v a d := by
    have h := H.c1 a d c b e (by simp [*])
    try rw [show ({a, d, c} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F484 : v {a, c, e} + w v a b + w v c d ≤ 1 + w v a c := by
    have h := H.c1 a c e b d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F485 : v {a, c, e} + w v a b + w v d e ≤ 1 + w v a e := by
    have h := H.c1 a e c b d (by simp [*])
    try rw [show ({a, e, c} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F490 : v {a, d, e} + w v a b + w v c d ≤ 1 + w v a d := by
    have h := H.c1 a d e b c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F491 : v {a, d, e} + w v a b + w v c e ≤ 1 + w v a e := by
    have h := H.c1 a e d b c (by simp [*])
    try rw [show ({a, e, d} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F493 : v {a, d, e} + w v b d + w v c e ≤ 1 + w v d e := by
    have h := H.c1 d e a b c (by simp [*])
    try rw [show ({d, e, a} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F495 : v {a, d, e} + w v b e + w v c d ≤ 1 + w v d e := by
    have h := H.c1 e d a b c (by simp [*])
    try rw [show ({e, d, a} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F496 : v {b, c, d} + w v a b + w v c e ≤ 1 + w v b c := by
    have h := H.c1 b c d a e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F497 : v {b, c, d} + w v a b + w v d e ≤ 1 + w v b d := by
    have h := H.c1 b d c a e (by simp [*])
    try rw [show ({b, d, c} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F499 : v {b, c, d} + w v a c + w v d e ≤ 1 + w v c d := by
    have h := H.c1 c d b a e (by simp [*])
    try rw [show ({c, d, b} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F502 : v {b, c, e} + w v a b + w v c d ≤ 1 + w v b c := by
    have h := H.c1 b c e a d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F503 : v {b, c, e} + w v a b + w v d e ≤ 1 + w v b e := by
    have h := H.c1 b e c a d (by simp [*])
    try rw [show ({b, e, c} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F505 : v {b, c, e} + w v a c + w v d e ≤ 1 + w v c e := by
    have h := H.c1 c e b a d (by simp [*])
    try rw [show ({c, e, b} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F508 : v {b, d, e} + w v a b + w v c d ≤ 1 + w v b d := by
    have h := H.c1 b d e a c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F509 : v {b, d, e} + w v a b + w v c e ≤ 1 + w v b e := by
    have h := H.c1 b e d a c (by simp [*])
    try rw [show ({b, e, d} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F511 : v {b, d, e} + w v a d + w v c e ≤ 1 + w v d e := by
    have h := H.c1 d e b a c (by simp [*])
    try rw [show ({d, e, b} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F513 : v {b, d, e} + w v a e + w v c d ≤ 1 + w v d e := by
    have h := H.c1 e d b a c (by simp [*])
    try rw [show ({e, d, b} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  obtain ⟨Lc, hLc⟩ : ∃ z : ℝ, z = max (max 0 (v {a, b, c} - w v a b)) (max (w v a c - xa) (w v b c - xb)) := ⟨_, rfl⟩
  obtain ⟨Uc, hUc⟩ : ∃ z : ℝ, z = min (min (m v c) (1 - w v a b - w v d e)) (min (1 - xb - v {a, d, e}) (1 - xa - v {b, d, e})) := ⟨_, rfl⟩
  obtain ⟨Ld, hLd⟩ : ∃ z : ℝ, z = max (max 0 (v {a, b, d} - w v a b)) (max (w v a d - xa) (w v b d - xb)) := ⟨_, rfl⟩
  obtain ⟨Ud, hUd⟩ : ∃ z : ℝ, z = min (min (m v d) (1 - w v a b - w v c e)) (min (1 - xb - v {a, c, e}) (1 - xa - v {b, c, e})) := ⟨_, rfl⟩
  obtain ⟨Le, hLe⟩ : ∃ z : ℝ, z = max (max 0 (v {a, b, e} - w v a b)) (max (w v a e - xa) (w v b e - xb)) := ⟨_, rfl⟩
  obtain ⟨Ue, hUe⟩ : ∃ z : ℝ, z = min (min (m v e) (1 - w v a b - w v c d)) (min (1 - xb - v {a, c, d}) (1 - xa - v {b, c, d})) := ⟨_, rfl⟩
  have LUc : Lc ≤ Uc := by
    rw [hLc, hUc]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · linarith only [F12, F15, F329]
    · linarith only [F115, F116, F122]
    · linarith only [F10, F15, F26, sab, fa]
    · linarith only [F62, F67, F78, sab, fb]
    · linarith only [F282]
    · linarith only [F283]
    · linarith only [F10, F31, sab, fa]
    · linarith only [F62, F83, sab, fb]
    · linarith only [F12, F329, fa]
    · linarith only [F12, F411, fa]
    · linarith only [F10, F26, sab, fa]
    · linarith only [F315]
    · linarith only [F64, F353, fb]
    · linarith only [F64, F423, fb]
    · linarith only [F303]
    · linarith only [F62, F78, sab, fb]
  have LUd : Ld ≤ Ud := by
    rw [hLd, hUd]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · linarith only [F12, F16, F337]
    · linarith only [F12, F16, F409]
    · linarith only [F10, F16, F25, sab, fa]
    · linarith only [F62, F68, F77, sab, fb]
    · linarith only [F286]
    · linarith only [F287]
    · linarith only [F10, F34, sab, fa]
    · linarith only [F62, F86, sab, fb]
    · linarith only [F12, F337, fa]
    · linarith only [F12, F408, fa]
    · linarith only [F10, F25, sab, fa]
    · linarith only [F311]
    · linarith only [F64, F361, fb]
    · linarith only [F64, F421, fb]
    · linarith only [F299]
    · linarith only [F62, F77, sab, fb]
  have LUe : Le ≤ Ue := by
    rw [hLe, hUe]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · linarith only [F64, F69, F369]
    · linarith only [F379]
    · linarith only [F10, F17, F24, sab, fa]
    · linarith only [F62, F69, F76, sab, fb]
    · linarith only [F290]
    · linarith only [F291]
    · linarith only [F10, F36, sab, fa]
    · linarith only [F62, F88, sab, fb]
    · linarith only [F12, F345, fa]
    · linarith only [F12, F407, fa]
    · linarith only [F10, F24, sab, fa]
    · linarith only [F307]
    · linarith only [F64, F369, fb]
    · linarith only [F64, F419, fb]
    · linarith only [F295]
    · linarith only [F62, F76, sab, fb]
  have cc : Lc = 0 ∨ Lc = v {a, b, c} - w v a b ∨ Lc = w v a c - xa ∨
      Lc = w v b c - xb := by rw [hLc]; exact max4 _ _ _ _
  have Cc : Uc = m v c ∨ Uc = 1 - w v a b - w v d e ∨
      Uc = 1 - xb - v {a, d, e} ∨
      Uc = 1 - xa - v {b, d, e} := by rw [hUc]; exact min4 _ _ _ _
  have cd : Ld = 0 ∨ Ld = v {a, b, d} - w v a b ∨ Ld = w v a d - xa ∨
      Ld = w v b d - xb := by rw [hLd]; exact max4 _ _ _ _
  have Cd : Ud = m v d ∨ Ud = 1 - w v a b - w v c e ∨
      Ud = 1 - xb - v {a, c, e} ∨
      Ud = 1 - xa - v {b, c, e} := by rw [hUd]; exact min4 _ _ _ _
  have ce : Le = 0 ∨ Le = v {a, b, e} - w v a b ∨ Le = w v a e - xa ∨
      Le = w v b e - xb := by rw [hLe]; exact max4 _ _ _ _
  have Ce : Ue = m v e ∨ Ue = 1 - w v a b - w v c d ∨
      Ue = 1 - xb - v {a, c, d} ∨
      Ue = 1 - xa - v {b, c, d} := by rw [hUe]; exact min4 _ _ _ _
  have sL : Lc + Ld + Le ≤ 1 - w v a b := by
    rcases cc with e0 | e0 | e0 | e0
    ·
      rcases cd with e1 | e1 | e1 | e1
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F7, F379]
        · rw [e0, e1, e2]; linarith only [F10, F15, F16, F23]
        · rw [e0, e1, e2]; linarith only [F10, F12, F15, F16, fa]
        · rw [e0, e1, e2]; linarith only [F62, F64, F67, F68, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F15, F17, F22]
        · rw [e0, e1, e2]; linarith only [F62, F67, F84]
        · rw [e0, e1, e2]; linarith only [F10, F15, F22, fa]
        · rw [e0, e1, e2]; linarith only [F62, F67, F74, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F12, F15, F17, fa]
        · rw [e0, e1, e2]; linarith only [F10, F15, F23, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F15, fa]
        · rw [e0, e1, e2]; linarith only [F372, sab]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F62, F64, F67, F69, fb]
        · rw [e0, e1, e2]; linarith only [F62, F67, F75, fb]
        · rw [e0, e1, e2]; linarith only [F364, sab]
        · rw [e0, e1, e2]; linarith only [F62, F64, F67, fb]
    ·
      rcases cd with e1 | e1 | e1 | e1
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F16, F17, F21]
        · rw [e0, e1, e2]; linarith only [F10, F16, F28]
        · rw [e0, e1, e2]; linarith only [F10, F16, F21, fa]
        · rw [e0, e1, e2]; linarith only [F62, F68, F73, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F17, F27]
        · rw [e0, e1, e2]; linarith only [F62, F94]
        · rw [e0, e1, e2]; linarith only [F10, F27, fa]
        · rw [e0, e1, e2]; linarith only [F62, F79, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F17, F21, fa]
        · rw [e0, e1, e2]; linarith only [F10, F28, fa]
        · rw [e0, e1, e2]; linarith only [F10, F21, fa]
        · rw [e0, e1, e2]; linarith only [F460, sab]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F62, F69, F73, fb]
        · rw [e0, e1, e2]; linarith only [F62, F80, fb]
        · rw [e0, e1, e2]; linarith only [F462, sab]
        · rw [e0, e1, e2]; linarith only [F62, F73, fb]
    ·
      rcases cd with e1 | e1 | e1 | e1
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F12, F16, F17, fa]
        · rw [e0, e1, e2]; linarith only [F10, F16, F23, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F16, fa]
        · rw [e0, e1, e2]; linarith only [F371, sab]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F17, F22, fa]
        · rw [e0, e1, e2]; linarith only [F10, F32, fa]
        · rw [e0, e1, e2]; linarith only [F10, F22, fa]
        · rw [e0, e1, e2]; linarith only [F466, sab]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F12, F17, fa]
        · rw [e0, e1, e2]; linarith only [F10, F23, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, fa]
        · rw [e0, e1, e2]; linarith only [F12, F404, sab, fa]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F219, F220, F227, sab]
        · rw [e0, e1, e2]; linarith only [F472, sab]
        · rw [e0, e1, e2]; linarith only [F12, F403, sab, fa]
        · rw [e0, e1, e2]; linarith only [F64, F412, sab, fb]
    ·
      rcases cd with e1 | e1 | e1 | e1
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F9, F64, F423, fb]
        · rw [e0, e1, e2]; linarith only [F62, F68, F75, fb]
        · rw [e0, e1, e2]; linarith only [F64, F68, F417, sab]
        · rw [e0, e1, e2]; linarith only [F62, F64, F68, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F62, F69, F74, fb]
        · rw [e0, e1, e2]; linarith only [F62, F84, fb]
        · rw [e0, e1, e2]; linarith only [F468, sab]
        · rw [e0, e1, e2]; linarith only [F62, F74, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F218, F219, F343, F359, sab]
        · rw [e0, e1, e2]; linarith only [F474, sab]
        · rw [e0, e1, e2]; linarith only [F12, F400, sab, fa]
        · rw [e0, e1, e2]; linarith only [F64, F414, sab, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F62, F64, F69, fb]
        · rw [e0, e1, e2]; linarith only [F62, F75, fb]
        · rw [e0, e1, e2]; linarith only [F64, F417, sab, fb]
        · rw [e0, e1, e2]; linarith only [F62, F64, fb]
  have sU : 1 - w v a b ≤ Uc + Ud + Ue := by
    rcases Cc with e0 | e0 | e0 | e0
    ·
      rcases Cd with e1 | e1 | e1 | e1
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F326]
        · rw [e0, e1, e2]; linarith only [F378]
        · rw [e0, e1, e2]; linarith only [F12, F294, F329, sab, fa]
        · rw [e0, e1, e2]; linarith only [F64, F306, F353, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F329, F345, F409]
        · rw [e0, e1, e2]; linarith only [F10, F218, F327, F329, F384, F407, F453]
        · rw [e0, e1, e2]; linarith only [F10, F24, F218, F384, F451, F478, sab, fa]
        · rw [e0, e1, e2]; linarith only [F62, F76, F218, F384, F457, F497, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F12, F298, F329, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F25, F166, F376, F403, F437, F484, F485, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F24, F297, sab, fa]
        · rw [e0, e1, e2]; linarith only [F299, F305, sab]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F64, F310, F353, sab, fb]
        · rw [e0, e1, e2]; linarith only [F64, F353, F502, sab, fb]
        · rw [e0, e1, e2]; linarith only [F114, F123, F138, F293, F309, sab]
        · rw [e0, e1, e2]; linarith only [F62, F76, F77, F91, F353, sab, fb]
    ·
      rcases Cd with e1 | e1 | e1 | e1
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F62, F114, F218, F337, F345, F361, F369, F377, F385, F392, F399]
        · rw [e0, e1, e2]; linarith only [F218, F327, F383, F392]
        · rw [e0, e1, e2]; linarith only [F12, F337, F479, sab, fa]
        · rw [e0, e1, e2]; linarith only [F62, F76, F220, F276, F392, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F166, F327, F391, F393]
        · rw [e0, e1, e2]; linarith only [F327]
        · rw [e0, e1, e2]; linarith only [F10, F24, F218, F405, F449, F478, F479, sab, fa]
        · rw [e0, e1, e2]; linarith only [F62, F76, F218, F449, F457, F497, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F25, F168, F272, F393, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F25, F166, F403, F437, F484, F485, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F25, F479, sab, fa]
        · rw [e0, e1, e2]; linarith only [F484, F499, sab]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F62, F77, F166, F393, F415, F437, F502, F503, sab, fb]
        · rw [e0, e1, e2]; linarith only [F62, F77, F166, F437, F445, F503, sab, fb]
        · rw [e0, e1, e2]; linarith only [F478, F505, sab]
        · rw [e0, e1, e2]; linarith only [F62, F76, F503, sab, fb]
    ·
      rcases Cd with e1 | e1 | e1 | e1
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F26, F301, F337, F345, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F26, F114, F377, F429, F491, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F24, F301, sab, fa]
        · rw [e0, e1, e2]; linarith only [F166, F176, F192, F301, F306, sab]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F12, F345, F491, sab, fa]
        · rw [e0, e1, e2]; linarith only [F26, F407, F409, F490, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F24, F491, sab, fa]
        · rw [e0, e1, e2]; linarith only [F62, F76, F166, F192, F231, F275, F276, F307, F449, F493, sab]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F26, F298, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F26, F484, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F24, F25, F26, F61, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F26, F114, F140, F166, F192, F277, F484, sab, fa]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F77, F218, F244, F276, F302, F310, F415, sab]
        · rw [e0, e1, e2]; linarith only [F495, F503, sab]
        · rw [e0, e1, e2]; linarith only [F10, F24, F114, F138, F218, F244, F278, F491, sab, fa]
        · rw [e0, e1, e2]; linarith only [F62, F76, F166, F192, F218, F244, F279, F503, sab, fb]
    ·
      rcases Cd with e1 | e1 | e1 | e1
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F64, F314, F361, sab, fb]
        · rw [e0, e1, e2]; linarith only [F62, F78, F114, F377, F433, F509, sab, fb]
        · rw [e0, e1, e2]; linarith only [F166, F190, F233, F279, F294, F313, F451, sab]
        · rw [e0, e1, e2]; linarith only [F62, F78, F306, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F62, F78, F114, F385, F433, F509, sab, fb]
        · rw [e0, e1, e2]; linarith only [F62, F78, F114, F425, F433, F509, sab, fb]
        · rw [e0, e1, e2]; linarith only [F10, F24, F166, F190, F218, F272, F451, F478, F509, F511, sab]
        · rw [e0, e1, e2]; linarith only [F62, F78, F496, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F218, F227, F242, F298, F314, sab]
        · rw [e0, e1, e2]; linarith only [F10, F25, F181, F218, F242, F272, F273, F439, F484, F508, F513, sab]
        · rw [e0, e1, e2]; linarith only [F10, F25, F166, F190, F218, F242, F279, F479, sab, fa]
        · rw [e0, e1, e2]; linarith only [F62, F78, F114, F140, F218, F242, F278, F496, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F62, F78, F310, sab, fb]
        · rw [e0, e1, e2]; linarith only [F62, F78, F502, sab, fb]
        · rw [e0, e1, e2]; linarith only [F62, F78, F114, F138, F166, F190, F277, F502, sab, fb]
        · rw [e0, e1, e2]; linarith only [F62, F78, F91, sab, fb]
  obtain ⟨xc, xd, xe, c1, c2, d1, d2, e1, e2, scde⟩ := between LUc LUd LUe sL sU
  have geL : ∀ p q r s : ℝ, p ≤ max (max p q) (max r s) ∧ q ≤ max (max p q) (max r s) ∧
      r ≤ max (max p q) (max r s) ∧ s ≤ max (max p q) (max r s) := fun p q r s =>
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have leU : ∀ p q r s : ℝ, min (min p q) (min r s) ≤ p ∧ min (min p q) (min r s) ≤ q ∧
      min (min p q) (min r s) ≤ r ∧ min (min p q) (min r s) ≤ s := fun p q r s =>
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have lc : 0 ≤ xc ∧ v {a, b, c} - w v a b ≤ xc ∧ w v a c - xa ≤ xc ∧ w v b c - xb ≤ xc := by
    have g := geL 0 (v {a, b, c} - w v a b) (w v a c - xa) (w v b c - xb)
    rw [← hLc] at g
    exact ⟨g.1.trans c1, g.2.1.trans c1, g.2.2.1.trans c1, g.2.2.2.trans c1⟩
  have uc : xc ≤ m v c ∧ xc ≤ 1 - w v a b - w v d e ∧ xc ≤ 1 - xb - v {a, d, e} ∧
      xc ≤ 1 - xa - v {b, d, e} := by
    have g := leU (m v c) (1 - w v a b - w v d e) (1 - xb - v {a, d, e}) (1 - xa - v {b, d, e})
    rw [← hUc] at g
    exact ⟨c2.trans g.1, c2.trans g.2.1, c2.trans g.2.2.1, c2.trans g.2.2.2⟩
  have ld : 0 ≤ xd ∧ v {a, b, d} - w v a b ≤ xd ∧ w v a d - xa ≤ xd ∧ w v b d - xb ≤ xd := by
    have g := geL 0 (v {a, b, d} - w v a b) (w v a d - xa) (w v b d - xb)
    rw [← hLd] at g
    exact ⟨g.1.trans d1, g.2.1.trans d1, g.2.2.1.trans d1, g.2.2.2.trans d1⟩
  have ud : xd ≤ m v d ∧ xd ≤ 1 - w v a b - w v c e ∧ xd ≤ 1 - xb - v {a, c, e} ∧
      xd ≤ 1 - xa - v {b, c, e} := by
    have g := leU (m v d) (1 - w v a b - w v c e) (1 - xb - v {a, c, e}) (1 - xa - v {b, c, e})
    rw [← hUd] at g
    exact ⟨d2.trans g.1, d2.trans g.2.1, d2.trans g.2.2.1, d2.trans g.2.2.2⟩
  have le : 0 ≤ xe ∧ v {a, b, e} - w v a b ≤ xe ∧ w v a e - xa ≤ xe ∧ w v b e - xb ≤ xe := by
    have g := geL 0 (v {a, b, e} - w v a b) (w v a e - xa) (w v b e - xb)
    rw [← hLe] at g
    exact ⟨g.1.trans e1, g.2.1.trans e1, g.2.2.1.trans e1, g.2.2.2.trans e1⟩
  have ue : xe ≤ m v e ∧ xe ≤ 1 - w v a b - w v c d ∧ xe ≤ 1 - xb - v {a, c, d} ∧
      xe ≤ 1 - xa - v {b, c, d} := by
    have g := leU (m v e) (1 - w v a b - w v c d) (1 - xb - v {a, c, d}) (1 - xa - v {b, c, d})
    rw [← hUe] at g
    exact ⟨e2.trans g.1, e2.trans g.2.1, e2.trans g.2.2.1, e2.trans g.2.2.2⟩
  obtain ⟨lc0, lct, lca, lcb⟩ := lc
  obtain ⟨ld0, ldt, lda, ldb⟩ := ld
  obtain ⟨le0, let_, lea, leb⟩ := le
  obtain ⟨ucm, ucw, uca, ucb⟩ := uc
  obtain ⟨udm, udw, uda, udb⟩ := ud
  obtain ⟨uem, uew, uea, ueb⟩ := ue
  have tcde : v {c, d, e} + w v a b ≤ 1 :=
    sup32 H (a := c) (b := d) (c := e) (d := a) (e := b) (by simp [*])
  obtain ⟨x, va, vb, vc, vd, ve⟩ := point n xa xb xc xd xe
  have w0ab := w0 H a b
  have xcore : x ∈ core v := by
    refine mk_core5 H n x ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [va, vb, vc, vd, ve]
    all_goals linarith only [sab, scde, tcde, lc0, lct, lca, lcb, ld0, ldt, lda, ldb, le0, let_, lea, leb,
      ucm, ucw, uca, ucb, udm, udw, uda, udb, uem, uew, uea, ueb, xa1, xb1, xa2, xb2, y0 a, y0 b]
  refine ⟨x, Or.inl (Or.inl xcore), {a, b}, ⟨a, by simp⟩, ?_, ?_⟩
  · rw [sum_pair ab, va, vb, sab]; rfl
  · intro i hi
    rcases mem_insert.1 hi with h | h
    · rw [h, va]; exact xa1
    · rw [mem_singleton.1 h, vb]; exact xb1


set_option maxHeartbeats 4000000 in
lemma E4 (H : Hyp v A) (s : Fin 5 → Fin 5) {y : Fin 5 → ℝ} (yi : y ∈ imputations v)
    (hk : ∀ k, z v A k ≤ y k) (hp : ∀ i j : Fin 5, i ≠ j → w v i j ≤ y i + y j)
    {a b c d e : Fin 5} (n : [a, b, c, d, e].Nodup)
    (hv : y a + y b + y c < v {a, b, c}) (big : 1 ≤ v {a, b, c} + m v d + m v e) :
    ∃ x ∈ K v A s, Dominates v x y := by
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have ys : y a + y b + y c + y d + y e = 1 := by rw [← sum5 n y, yi.1, H.one]
  have ab : a ≠ b := by
    intro h; rw [h] at n; simp at n
  have ba : b ≠ a := Ne.symm ab
  have ac : a ≠ c := by
    intro h; rw [h] at n; simp at n
  have ca : c ≠ a := Ne.symm ac
  have ad : a ≠ d := by
    intro h; rw [h] at n; simp at n
  have da : d ≠ a := Ne.symm ad
  have ae : a ≠ e := by
    intro h; rw [h] at n; simp at n
  have ea : e ≠ a := Ne.symm ae
  have bc : b ≠ c := by
    intro h; rw [h] at n; simp at n
  have cb : c ≠ b := Ne.symm bc
  have bd : b ≠ d := by
    intro h; rw [h] at n; simp at n
  have db : d ≠ b := Ne.symm bd
  have be : b ≠ e := by
    intro h; rw [h] at n; simp at n
  have eb : e ≠ b := Ne.symm be
  have cd : c ≠ d := by
    intro h; rw [h] at n; simp at n
  have dc : d ≠ c := Ne.symm cd
  have ce : c ≠ e := by
    intro h; rw [h] at n; simp at n
  have ec : e ≠ c := Ne.symm ce
  have de : d ≠ e := by
    intro h; rw [h] at n; simp at n
  have ed : e ≠ d := Ne.symm de
  have sba : w v b a = w v a b := ws _ _
  have sca : w v c a = w v a c := ws _ _
  have sda : w v d a = w v a d := ws _ _
  have sea : w v e a = w v a e := ws _ _
  have scb : w v c b = w v b c := ws _ _
  have sdb : w v d b = w v b d := ws _ _
  have seb : w v e b = w v b e := ws _ _
  have sdc : w v d c = w v c d := ws _ _
  have sec : w v e c = w v c e := ws _ _
  have sed : w v e d = w v d e := ws _ _
  have tde : v {a, b, c} + w v d e ≤ 1 := sup32 H n
  have fde := L0 H de
  have zde := zz H de
  have ym : ∀ i j k : Fin 5, [i, j, k].Nodup → w v j k ≤ y j + y k → y i + y j + y k < v {i, j, k} →
      y i < m v i := by
    intro i j k n3 h h'
    have := alpha H n3
    linarith
  have vbac : v {b, a, c} = v {a, b, c} := by rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
    ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]]
  have vcab : v {c, a, b} = v {a, b, c} := by rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
    ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]]
  have yma : y a < m v a := ym a b c (by simp [*]) (hp b c bc) hv
  have ymb : y b < m v b := ym b a c (by simp [*]) (hp a c ac) (by rw [vbac]; linarith only [hv])
  have ymc : y c < m v c := ym c a b (by simp [*]) (hp a b ab) (by rw [vcab]; linarith only [hv])
  obtain ⟨la, hla⟩ : ∃ z : ℝ, 2 * z = v {a, b, c} + w v a d + w v a e - 1 :=
    ⟨(v {a, b, c} + w v a d + w v a e - 1) / 2, by ring⟩
  have lma : la ≤ m v a := by
    have g1 := h1 H (a := a) (b := d) (by simp [*])
    have g2 := h1 H (a := a) (b := e) (by simp [*])
    linarith only [hla, g1, g2, fde, tde]
  obtain ⟨lb, hlb⟩ : ∃ z : ℝ, 2 * z = v {a, b, c} + w v b d + w v b e - 1 :=
    ⟨(v {a, b, c} + w v b d + w v b e - 1) / 2, by ring⟩
  have lmb : lb ≤ m v b := by
    have g1 := h1 H (a := b) (b := d) (by simp [*])
    have g2 := h1 H (a := b) (b := e) (by simp [*])
    linarith only [hlb, g1, g2, fde, tde]
  obtain ⟨lc, hlc⟩ : ∃ z : ℝ, 2 * z = v {a, b, c} + w v c d + w v c e - 1 :=
    ⟨(v {a, b, c} + w v c d + w v c e - 1) / 2, by ring⟩
  have lmc : lc ≤ m v c := by
    have g1 := h1 H (a := c) (b := d) (by simp [*])
    have g2 := h1 H (a := c) (b := e) (by simp [*])
    linarith only [hlc, g1, g2, fde, tde]
  have Cab : la + lb ≤ w v a b := by
    have h := H.c6 a b c d e (by simp [*])
    try rw [show ({a, b, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, hla, hlb, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have Cac : la + lc ≤ w v a c := by
    have h := H.c6 a c b d e (by simp [*])
    try rw [show ({a, c, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, hla, hlc, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have Cbc : lb + lc ≤ w v b c := by
    have h := H.c6 b c a d e (by simp [*])
    try rw [show ({b, c, a} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, hlb, hlc, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have pda := hp a d (by simp [*])
  have pea := hp a e (by simp [*])
  have pdb := hp b d (by simp [*])
  have peb := hp b e (by simp [*])
  have pdc := hp c d (by simp [*])
  have pec := hp c e (by simp [*])
  have pab := hp a b ab
  have pac := hp a c ac
  have pbc := hp b c bc
  have Zlt : max (y a) la + max (y b) lb + max (y c) lc < v {a, b, c} := by
    rcases max_cases (y a) la with ⟨ea, ga⟩ | ⟨ea, ga⟩ <;>
    rcases max_cases (y b) lb with ⟨eb, gb⟩ | ⟨eb, gb⟩ <;>
    rcases max_cases (y c) lc with ⟨ec, gc⟩ | ⟨ec, gc⟩ <;>
    rw [ea, eb, ec] <;>
    linarith only [hv, ys, ga, gb, gc, Cab, Cac, Cbc, pab, pac, pbc, pda, pea, pdb, peb, pdc, pec,
      hla, hlb, hlc]
  have Mge : v {a, b, c} ≤ m v a + m v b + m v c := by
    have := H.h2 d e a b c (by simp [*])
    linarith only [this, tde]
  obtain ⟨ua, ub, uc, ya, yb, yc, um_a, um_b, um_c, la_, lb_, lc_, us⟩ :=
    spread (le_max_left (y a) la) (le_max_left (y b) lb) (le_max_left (y c) lc) yma ymb ymc
      (max_le yma.le lma) (max_le ymb.le lmb) (max_le ymc.le lmc) Zlt Mge
  have uma : ua ≤ m v a := um_a
  have fua : z v A a ≤ ua := (hk a).trans ya.le
  have lama : v {a, b, c} + w v a d + w v a e - 1 ≤ 2 * ua := by
    linarith only [hla, (le_max_right (y a) la).trans la_]
  have umb : ub ≤ m v b := um_b
  have fub : z v A b ≤ ub := (hk b).trans yb.le
  have lamb : v {a, b, c} + w v b d + w v b e - 1 ≤ 2 * ub := by
    linarith only [hlb, (le_max_right (y b) lb).trans lb_]
  have umc : uc ≤ m v c := um_c
  have fuc : z v A c ≤ uc := (hk c).trans yc.le
  have lamc : v {a, b, c} + w v c d + w v c e - 1 ≤ 2 * uc := by
    linarith only [hlc, (le_max_right (y c) lc).trans lc_]
  have uwab : w v a b ≤ ua + ub := by linarith only [pab, ya, yb]
  have uwac : w v a c ≤ ua + uc := by linarith only [pac, ya, yc]
  have uwbc : w v b c ≤ ub + uc := by linarith only [pbc, yb, yc]
  have G10 : 3*f v a + 1 = w v a b + w v a c + w v a d + w v a e := by
    have h := f3 (v := v) (k := a) (a := b) (b := c) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G12 : f v a ≤ z v A a := by
    have h := fz H a
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G21 : v {a, b, c} ≤ w v a b + w v a c - 3*f v a + 2*z v A a := by
    have h := one H (k := a) (a := b) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G27 : v {a, b, c} + v {a, b, d} ≤ w v a b + w v a c + w v a b + w v a d - 3*f v a + z v A a := by
    have h := two H (k := a) (a := b) (b := c) (c := b) (d := d) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np cb cd))
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G28 : v {a, b, c} + v {a, b, e} ≤ w v a b + w v a c + w v a b + w v a e - 3*f v a + z v A a := by
    have h := two H (k := a) (a := b) (b := c) (c := b) (d := e) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np cb ce))
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G29 : v {a, b, c} + v {a, c, d} ≤ w v a b + w v a c + w v a c + w v a d - 3*f v a + z v A a := by
    have h := two H (k := a) (a := b) (b := c) (c := c) (d := d) (by simp [*]) (by simp [*]) (np bc bd)
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G30 : v {a, b, c} + v {a, c, e} ≤ w v a b + w v a c + w v a c + w v a e - 3*f v a + z v A a := by
    have h := two H (k := a) (a := b) (b := c) (c := c) (d := e) (by simp [*]) (by simp [*]) (np bc be)
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G42 : v {a, b, c} + v {a, b, d} + v {a, b, e} ≤ w v a b + w v a c + w v a b + w v a d + w v a b + w v a e - 3*f v a := by
    have h := three H (k := a) (a := b) (b := c) (c := b) (d := d) (e := b) (g := e) (by simp [*]) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np cb cd)) (by rw [pair_comm]; exact (np cb ce)) (by rw [pair_comm]; exact (np db de))
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G44 : v {a, b, c} + v {a, b, d} + v {a, c, e} ≤ w v a b + w v a c + w v a b + w v a d + w v a c + w v a e - 3*f v a := by
    have h := three H (k := a) (a := b) (b := c) (c := b) (d := d) (e := c) (g := e) (by simp [*]) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np cb cd)) (np bc be) (np bc be)
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G46 : v {a, b, c} + v {a, b, e} + v {a, c, d} ≤ w v a b + w v a c + w v a b + w v a e + w v a c + w v a d - 3*f v a := by
    have h := three H (k := a) (a := b) (b := c) (c := b) (d := e) (e := c) (g := d) (by simp [*]) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np cb ce)) (np bc bd) (np bc bd)
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G49 : v {a, b, c} + v {a, c, d} + v {a, c, e} ≤ w v a b + w v a c + w v a c + w v a d + w v a c + w v a e - 3*f v a := by
    have h := three H (k := a) (a := b) (b := c) (c := c) (d := d) (e := c) (g := e) (by simp [*]) (by simp [*]) (by simp [*]) (np bc bd) (np bc be) (by rw [pair_comm]; exact (np dc de))
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G62 : 3*f v b + 1 = w v a b + w v b c + w v b d + w v b e := by
    have h := f3 (v := v) (k := b) (a := a) (b := c) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G79 : v {a, b, c} + v {a, b, d} ≤ w v a b + w v b c + w v a b + w v b d - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := c) (c := a) (d := d) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np ca cd))
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G80 : v {a, b, c} + v {a, b, e} ≤ w v a b + w v b c + w v a b + w v b e - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := c) (c := a) (d := e) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np ca ce))
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G81 : v {a, b, c} + v {b, c, d} ≤ w v a b + w v b c + w v b c + w v b d - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := c) (c := c) (d := d) (by simp [*]) (by simp [*]) (np ac ad)
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G82 : v {a, b, c} + v {b, c, e} ≤ w v a b + w v b c + w v b c + w v b e - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := c) (c := c) (d := e) (by simp [*]) (by simp [*]) (np ac ae)
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G86 : v {a, b, d} + v {b, c, e} ≤ w v a b + w v b d + w v b c + w v b e - 3*f v b + z v A b := by
    have h := two H (k := b) (a := a) (b := d) (c := c) (d := e) (by simp [*]) (by simp [*]) (np ac ae)
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G98 : v {a, b, c} + v {a, b, e} + v {b, c, d} ≤ w v a b + w v b c + w v a b + w v b e + w v b c + w v b d - 3*f v b := by
    have h := three H (k := b) (a := a) (b := c) (c := a) (d := e) (e := c) (g := d) (by simp [*]) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np ca ce)) (np ac ad) (np ac ad)
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G101 : v {a, b, c} + v {b, c, d} + v {b, c, e} ≤ w v a b + w v b c + w v b c + w v b d + w v b c + w v b e - 3*f v b := by
    have h := three H (k := b) (a := a) (b := c) (c := c) (d := d) (e := c) (g := e) (by simp [*]) (by simp [*]) (by simp [*]) (np ac ad) (np ac ae) (by rw [pair_comm]; exact (np dc de))
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G114 : 3*f v c + 1 = w v a c + w v b c + w v c d + w v c e := by
    have h := f3 (v := v) (k := c) (a := a) (b := b) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G125 : v {a, b, c} ≤ w v a c + w v b c - 3*f v c + 2*z v A c := by
    have h := one H (k := c) (a := a) (b := b) (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G131 : v {a, b, c} + v {a, c, d} ≤ w v a c + w v b c + w v a c + w v c d - 3*f v c + z v A c := by
    have h := two H (k := c) (a := a) (b := b) (c := a) (d := d) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np ba bd))
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({c, a, d} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G132 : v {a, b, c} + v {a, c, e} ≤ w v a c + w v b c + w v a c + w v c e - 3*f v c + z v A c := by
    have h := two H (k := c) (a := a) (b := b) (c := a) (d := e) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np ba be))
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({c, a, e} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G133 : v {a, b, c} + v {b, c, d} ≤ w v a c + w v b c + w v b c + w v c d - 3*f v c + z v A c := by
    have h := two H (k := c) (a := a) (b := b) (c := b) (d := d) (by simp [*]) (by simp [*]) (np ab ad)
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({c, b, d} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G134 : v {a, b, c} + v {b, c, e} ≤ w v a c + w v b c + w v b c + w v c e - 3*f v c + z v A c := by
    have h := two H (k := c) (a := a) (b := b) (c := b) (d := e) (by simp [*]) (by simp [*]) (np ab ae)
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({c, b, e} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G138 : v {a, c, d} + v {b, c, e} ≤ w v a c + w v c d + w v b c + w v c e - 3*f v c + z v A c := by
    have h := two H (k := c) (a := a) (b := d) (c := b) (d := e) (by simp [*]) (by simp [*]) (np ab ae)
    try rw [show ({c, a, d} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({c, b, e} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G150 : v {a, b, c} + v {a, c, e} + v {b, c, d} ≤ w v a c + w v b c + w v a c + w v c e + w v b c + w v c d - 3*f v c := by
    have h := three H (k := c) (a := a) (b := b) (c := a) (d := e) (e := b) (g := d) (by simp [*]) (by simp [*]) (by simp [*]) (by rw [pair_comm]; exact (np ba be)) (np ab ad) (np ab ad)
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({c, a, e} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    try rw [show ({c, b, d} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G166 : 3*f v d + 1 = w v a d + w v b d + w v c d + w v d e := by
    have h := f3 (v := v) (k := d) (a := a) (b := b) (c := c) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G168 : f v d ≤ z v A d := by
    have h := fz H d
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G169 : z v A d ≤ m v d := by
    have h := zm H d
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G218 : 3*f v e + 1 = w v a e + w v b e + w v c e + w v d e := by
    have h := f3 (v := v) (k := e) (a := a) (b := b) (c := c) (d := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G270 : z v A a + z v A b ≤ w v a b := by
    have h := zz H (a := a) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G271 : z v A a + z v A c ≤ w v a c := by
    have h := zz H (a := a) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G274 : z v A b + z v A c ≤ w v b c := by
    have h := zz H (a := b) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G286 : v {a, b, d} ≤ m v d + w v a b := by
    have h := alpha H (a := d) (b := a) (c := b) (by simp [*])
    try rw [show ({d, a, b} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G287 : v {a, b, d} + w v c e ≤ 1 := by
    have h := sup32 H (a := a) (b := b) (c := d) (d := c) (e := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G290 : v {a, b, e} ≤ m v e + w v a b := by
    have h := alpha H (a := e) (b := a) (c := b) (by simp [*])
    try rw [show ({e, a, b} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G291 : v {a, b, e} + w v c d ≤ 1 := by
    have h := sup32 H (a := a) (b := b) (c := e) (d := c) (e := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G294 : v {a, c, d} ≤ m v d + w v a c := by
    have h := alpha H (a := d) (b := a) (c := c) (by simp [*])
    try rw [show ({d, a, c} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G295 : v {a, c, d} + w v b e ≤ 1 := by
    have h := sup32 H (a := a) (b := c) (c := d) (d := b) (e := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G298 : v {a, c, e} ≤ m v e + w v a c := by
    have h := alpha H (a := e) (b := a) (c := c) (by simp [*])
    try rw [show ({e, a, c} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G299 : v {a, c, e} + w v b d ≤ 1 := by
    have h := sup32 H (a := a) (b := c) (c := e) (d := b) (e := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G306 : v {b, c, d} ≤ m v d + w v b c := by
    have h := alpha H (a := d) (b := b) (c := c) (by simp [*])
    try rw [show ({d, b, c} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G307 : v {b, c, d} + w v a e ≤ 1 := by
    have h := sup32 H (a := b) (b := c) (c := d) (d := a) (e := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G310 : v {b, c, e} ≤ m v e + w v b c := by
    have h := alpha H (a := e) (b := b) (c := c) (by simp [*])
    try rw [show ({e, b, c} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G311 : v {b, c, e} + w v a d ≤ 1 := by
    have h := sup32 H (a := b) (b := c) (c := e) (d := a) (e := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G337 : w v a d ≤ m v d + f v a := by
    have h := h1 H (a := d) (b := a) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G345 : w v a e ≤ m v e + f v a := by
    have h := h1 H (a := e) (b := a) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G351 : w v b c + w v b d + w v c d + 2*w v a e ≤ 2 := by
    have h := L3T H (a := a) (b := e) (i := b) (j := c) (k := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G361 : w v b d ≤ m v d + f v b := by
    have h := h1 H (a := d) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G369 : w v b e ≤ m v e + f v b := by
    have h := h1 H (a := e) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G375 : w v a c + w v a d + w v c d + 2*w v b e ≤ 2 := by
    have h := L3T H (a := b) (b := e) (i := a) (j := c) (k := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G377 : w v c d ≤ m v d + f v c := by
    have h := h1 H (a := d) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G385 : w v c e ≤ m v e + f v c := by
    have h := h1 H (a := e) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G393 : w v d e ≤ m v e + f v d := by
    have h := h1 H (a := e) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G399 : w v a b + w v a c + w v b c + 2*w v d e ≤ 2 := by
    have h := L3T H (a := d) (b := e) (i := a) (j := b) (k := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G460 : v {a, b, c} + w v a d + w v b e ≤ 1 + w v a b := by
    have h := H.c1 a b c d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G461 : v {a, b, c} + w v a d + w v c e ≤ 1 + w v a c := by
    have h := H.c1 a c b d e (by simp [*])
    try rw [show ({a, c, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G462 : v {a, b, c} + w v b d + w v a e ≤ 1 + w v a b := by
    have h := H.c1 b a c d e (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G463 : v {a, b, c} + w v b d + w v c e ≤ 1 + w v b c := by
    have h := H.c1 b c a d e (by simp [*])
    try rw [show ({b, c, a} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G464 : v {a, b, c} + w v c d + w v a e ≤ 1 + w v a c := by
    have h := H.c1 c a b d e (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G465 : v {a, b, c} + w v c d + w v b e ≤ 1 + w v b c := by
    have h := H.c1 c b a d e (by simp [*])
    try rw [show ({c, b, a} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G469 : v {a, b, d} + w v b c + w v d e ≤ 1 + w v b d := by
    have h := H.c1 b d a c e (by simp [*])
    try rw [show ({b, d, a} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G475 : v {a, b, e} + w v b c + w v d e ≤ 1 + w v b e := by
    have h := H.c1 b e a c d (by simp [*])
    try rw [show ({b, e, a} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G481 : v {a, c, d} + w v b c + w v d e ≤ 1 + w v c d := by
    have h := H.c1 c d a b e (by simp [*])
    try rw [show ({c, d, a} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G487 : v {a, c, e} + w v b c + w v d e ≤ 1 + w v c e := by
    have h := H.c1 c e a b d (by simp [*])
    try rw [show ({c, e, a} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G497 : v {b, c, d} + w v a b + w v d e ≤ 1 + w v b d := by
    have h := H.c1 b d c a e (by simp [*])
    try rw [show ({b, d, c} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G505 : v {b, c, e} + w v a c + w v d e ≤ 1 + w v c e := by
    have h := H.c1 c e b a d (by simp [*])
    try rw [show ({c, e, b} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G520 : v {a, b, c} + w v a d + 2*f v e ≤ 1 + w v a e := by
    have h := H.c2 a b c d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G521 : v {a, b, c} + w v b d + 2*f v e ≤ 1 + w v b e := by
    have h := H.c2 b a c d e (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G522 : v {a, b, c} + w v c d + 2*f v e ≤ 1 + w v c e := by
    have h := H.c2 c a b d e (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G523 : v {a, b, c} + w v a e + 2*f v d ≤ 1 + w v a d := by
    have h := H.c2 a b c e d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G524 : v {a, b, c} + w v b e + 2*f v d ≤ 1 + w v b d := by
    have h := H.c2 b a c e d (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G525 : v {a, b, c} + w v c e + 2*f v d ≤ 1 + w v c d := by
    have h := H.c2 c a b e d (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  obtain ⟨Ld, hLd⟩ : ∃ z : ℝ, z = max (f v d) (max (w v a d - ua) (max (w v b d - ub) (max (w v c d - uc) (max (v {a, b, d} - ua - ub) (max (v {a, c, d} - ua - uc) (v {b, c, d} - ub - uc)))))) := ⟨_, rfl⟩
  have Ldm : Ld ≤ m v d := by
    rw [hLd]
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (?_))))))
    · linarith only [G168, G169]
    · linarith only [G12, G337, fua]
    · linarith only [G62, G361, uwab, uwbc, lamb, us]
    · linarith only [G114, G377, uwac, uwbc, lamc, us]
    · linarith only [G286, uwab]
    · linarith only [G294, uwac]
    · linarith only [G306, uwbc]
  have cd : Ld = f v d ∨ Ld = w v a d - ua ∨ Ld = w v b d - ub ∨ Ld = w v c d - uc ∨ Ld = v {a, b, d} - ua - ub ∨ Ld = v {a, c, d} - ua - uc ∨ Ld = v {b, c, d} - ub - uc := by rw [hLd]; exact max7 _ _ _ _ _ _ _
  have gd : f v d ≤ Ld ∧ w v a d - ua ≤ Ld ∧ w v b d - ub ≤ Ld ∧ w v c d - uc ≤ Ld ∧ v {a, b, d} - ua - ub ≤ Ld ∧ v {a, c, d} - ua - uc ≤ Ld ∧ v {b, c, d} - ub - uc ≤ Ld := by rw [hLd]; exact le7 _ _ _ _ _ _ _
  obtain ⟨Le, hLe⟩ : ∃ z : ℝ, z = max (f v e) (max (w v a e - ua) (max (w v b e - ub) (max (w v c e - uc) (max (v {a, b, e} - ua - ub) (max (v {a, c, e} - ua - uc) (v {b, c, e} - ub - uc)))))) := ⟨_, rfl⟩
  have Lem : Le ≤ m v e := by
    rw [hLe]
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (?_))))))
    · linarith only [G114, G166, G218, G351, G375, G385, G393]
    · linarith only [G10, G345, uwab, uwac, lama, us]
    · linarith only [G62, G369, uwab, uwbc, lamb, us]
    · linarith only [G114, G385, uwac, uwbc, lamc, us]
    · linarith only [G290, uwab]
    · linarith only [G298, uwac]
    · linarith only [G310, uwbc]
  have ce : Le = f v e ∨ Le = w v a e - ua ∨ Le = w v b e - ub ∨ Le = w v c e - uc ∨ Le = v {a, b, e} - ua - ub ∨ Le = v {a, c, e} - ua - uc ∨ Le = v {b, c, e} - ub - uc := by rw [hLe]; exact max7 _ _ _ _ _ _ _
  have ge : f v e ≤ Le ∧ w v a e - ua ≤ Le ∧ w v b e - ub ≤ Le ∧ w v c e - uc ≤ Le ∧ v {a, b, e} - ua - ub ≤ Le ∧ v {a, c, e} - ua - uc ≤ Le ∧ v {b, c, e} - ub - uc ≤ Le := by rw [hLe]; exact le7 _ _ _ _ _ _ _
  have LL : Ld + Le ≤ 1 - v {a, b, c} := by
    rcases cd with e0 | e0 | e0 | e0 | e0 | e0 | e0
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G10, G21, G114, G125, G166, G271, G399, G462, G463, G520, G522]
      · rw [e0, e1]; linarith only [G523, lama]
      · rw [e0, e1]; linarith only [G524, lamb]
      · rw [e0, e1]; linarith only [G525, lamc]
      · rw [e0, e1]; linarith only [G10, G28, G62, G80, G166, G270, G465, G475, uwab]
      · rw [e0, e1]; linarith only [G10, G30, G114, G132, G166, G271, G463, G487, uwac]
      · rw [e0, e1]; linarith only [G62, G82, G114, G134, G166, G274, G461, G505, uwbc]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G520, lama]
      · rw [e0, e1]; linarith only [lama]
      · rw [e0, e1]; linarith only [G460, uwab]
      · rw [e0, e1]; linarith only [G461, uwac]
      · rw [e0, e1]; linarith only [G10, G28, fua, uwab]
      · rw [e0, e1]; linarith only [G10, G30, fua, uwac]
      · rw [e0, e1]; linarith only [G311, us]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G521, lamb]
      · rw [e0, e1]; linarith only [G462, uwab]
      · rw [e0, e1]; linarith only [lamb]
      · rw [e0, e1]; linarith only [G463, uwbc]
      · rw [e0, e1]; linarith only [G62, G80, fub, uwab]
      · rw [e0, e1]; linarith only [G299, us]
      · rw [e0, e1]; linarith only [G62, G82, fub, uwbc]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G522, lamc]
      · rw [e0, e1]; linarith only [G464, uwac]
      · rw [e0, e1]; linarith only [G465, uwbc]
      · rw [e0, e1]; linarith only [lamc]
      · rw [e0, e1]; linarith only [G291, us]
      · rw [e0, e1]; linarith only [G114, G132, fuc, uwac]
      · rw [e0, e1]; linarith only [G114, G134, fuc, uwbc]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G10, G27, G62, G79, G218, G270, G463, G469, uwab]
      · rw [e0, e1]; linarith only [G10, G27, fua, uwab]
      · rw [e0, e1]; linarith only [G62, G79, fub, uwab]
      · rw [e0, e1]; linarith only [G287, us]
      · rw [e0, e1]; linarith only [G10, G42, uwab]
      · rw [e0, e1]; linarith only [G10, G44, uwab, uwac]
      · rw [e0, e1]; linarith only [G62, G86, fub, us]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G10, G29, G114, G131, G218, G271, G465, G481, uwac]
      · rw [e0, e1]; linarith only [G10, G29, fua, uwac]
      · rw [e0, e1]; linarith only [G295, us]
      · rw [e0, e1]; linarith only [G114, G131, fuc, uwac]
      · rw [e0, e1]; linarith only [G10, G46, uwab, uwac]
      · rw [e0, e1]; linarith only [G10, G49, uwac]
      · rw [e0, e1]; linarith only [G114, G138, fuc, us]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G62, G81, G114, G133, G218, G274, G462, G497, uwbc]
      · rw [e0, e1]; linarith only [G307, us]
      · rw [e0, e1]; linarith only [G62, G81, fub, uwbc]
      · rw [e0, e1]; linarith only [G114, G133, fuc, uwbc]
      · rw [e0, e1]; linarith only [G62, G98, uwab, uwbc]
      · rw [e0, e1]; linarith only [G114, G150, uwac, uwbc]
      · rw [e0, e1]; linarith only [G62, G101, uwbc]
  have sha : v {a, b, c} + v {a, d, e} ≤ 1 + z v A a := by
    have h := share H (k := a) (a := b) (b := c) (c := d) (d := e) (by simp [*])
    try rw [show ({a, b, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    exact h
  have shb : v {a, b, c} + v {b, d, e} ≤ 1 + z v A b := by
    have h := share H (k := b) (a := a) (b := c) (c := d) (d := e) (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    exact h
  have shc : v {a, b, c} + v {c, d, e} ≤ 1 + z v A c := by
    have h := share H (k := c) (a := a) (b := b) (c := d) (d := e) (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    exact h
  obtain ⟨xd, xe, dl, dm, el, em, sde⟩ : ∃ xd xe : ℝ, Ld ≤ xd ∧ xd ≤ m v d ∧ Le ≤ xe ∧ xe ≤ m v e ∧
      xd + xe = 1 - v {a, b, c} := by
    refine ⟨max Ld (1 - v {a, b, c} - m v e), 1 - v {a, b, c} - max Ld (1 - v {a, b, c} - m v e),
      le_max_left _ _, max_le Ldm (by linarith only [big]), ?_, ?_, by ring⟩
    · have := max_le (show Ld ≤ 1 - v {a, b, c} - Le by linarith only [LL])
        (show 1 - v {a, b, c} - m v e ≤ 1 - v {a, b, c} - Le by linarith only [Lem])
      linarith only [this]
    · linarith only [le_max_right Ld (1 - v {a, b, c} - m v e)]
  obtain ⟨df, dwa, dwb, dwc, dab, dac, dbc⟩ := gd
  obtain ⟨ef, ewa, ewb, ewc, eab, eac, ebc⟩ := ge
  obtain ⟨x, va, vb, vc, vd, ve⟩ := point n ua ub uc xd xe
  have fd := (H.fpos d).le
  have fe := (H.fpos e).le
  have xcore : x ∈ core v := by
    refine mk_core5 H n x ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [va, vb, vc, vd, ve]
    all_goals linarith only [us, sde, tde, dl, dm, el, em, df, dwa, dwb, dwc, dab, dac, dbc, ef, ewa,
      ewb, ewc, eab, eac, ebc, sha, shb, shc, ya, yb, yc, um_a, um_b, um_c, fua, fub, fuc, fd, fe,
      uwab, uwac, uwbc, y0 a, y0 b, y0 c]
  refine ⟨x, Or.inl (Or.inl xcore), {a, b, c}, ⟨a, by simp⟩, ?_, ?_⟩
  · rw [sum3 (by simp [*] : [a, b, c].Nodup), va, vb, vc]; exact us.le
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with h | h | h <;> rw [h]
    · rw [va]; exact ya
    · rw [vb]; exact yb
    · rw [vc]; exact yc


set_option maxHeartbeats 1000000 in
lemma E3 (H : Hyp v A) (s : Fin 5 → Fin 5) {y : Fin 5 → ℝ} (yi : y ∈ imputations v)
    (hy : y ∉ K v A s) (hk : ∀ k, z v A k ≤ y k)
    (hp : ∀ a b : Fin 5, a ≠ b → w v a b ≤ y a + y b)
    (nobig : ∀ i j k d e : Fin 5, [i, j, k, d, e].Nodup → y i + y j + y k < v {i, j, k} →
      v {i, j, k} + m v d + m v e < 1) :
    ∃ x ∈ K v A s, Dominates v x y := by
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have ys : ∑ i, y i = 1 := by rw [yi.1, H.one]
  have yf : ∀ i, f v i ≤ y i := fun i => (fz H i).trans (hk i)
  obtain ⟨r, hr⟩ : ∃ r, m v r < y r := by
    by_contra hc
    have le : ∀ r, y r ≤ m v r := fun r => not_lt.1 (fun h => hc ⟨r, h⟩)
    apply hy
    refine Or.inl (Or.inl (mk_core H ys y0 hp le (fun i j k n3 => ?_)))
    obtain ⟨d, e, n5⟩ := two_more i j k n3
    by_contra h
    rw [not_le] at h
    have := nobig i j k d e n5 h
    have s5 := sum5 n5 y
    rw [ys] at s5
    linarith only [this, s5, h, le d, le e]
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
    rw [not_lt] at hc
    have h7 := H.h7 r i j k l n5
    have n5' : [j, k, l, r, i].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n5 ⊢
      obtain ⟨⟨a1, a2, a3, a4, -⟩, ⟨b1, b2, b3, -⟩, ⟨c1, c2, -⟩, ⟨d1, -⟩, -⟩ := n5
      exact ⟨⟨c1, c2, Ne.symm a2, Ne.symm b1, by simp⟩, ⟨d1, Ne.symm a3, Ne.symm b2, by simp⟩,
        ⟨Ne.symm a4, Ne.symm b3, by simp⟩, ⟨a1, by simp⟩, by simp, List.nodup_nil⟩
    have n5'' := n5
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n5''
    obtain ⟨-, -, ⟨jk, jl⟩, kl⟩ := n5''
    have half : (w v j k + w v j l + w v k l) / 2 ≤ y j + y k + y l := by
      linarith only [hp j k jk, hp j l jl, hp k l kl]
    rcases max_cases (v {j, k, l}) ((w v j k + w v j l + w v k l) / 2) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at h7
      have := nobig j k l r i n5' (by linarith only [h7, s5, hc, hr])
      linarith only [this, h7]
    · rw [e] at h7
      linarith only [h7, s5, hc, hr, half]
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
    have h1 := VNM.Arm.h1 H (a := r) (b := i) (Ne.symm h)
    rw [ws (v := v) r i] at h1
    rw [xr]; linarith [yf i, gt i h]
  have xcore : x ∈ core v := by
    have p2 : ∀ i j : Fin 5, i ≠ j → w v i j ≤ x i + x j := by
      intro i j ij
      by_cases hi : i = r
      · rw [hi] at ij ⊢
        have := xp j (Ne.symm ij)
        rw [ws (v := v) r j]; linarith
      by_cases hj : j = r
      · rw [hj]; exact xp i hi
      linarith [hp i j ij, gt i hi, gt j hj]
    have x0 : ∀ i, 0 ≤ x i := by
      intro i
      by_cases h : i = r
      · rw [h, xr]; exact m0 H r
      · linarith [y0 i, gt i h]
    refine mk_core H xs x0 p2 le (fun i j k n3 => ?_)
    have n3' := n3
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n3'
    obtain ⟨⟨ij, ik⟩, jk⟩ := n3'
    have withr : ∀ p q : Fin 5, [r, p, q].Nodup → v {r, p, q} ≤ x r + x p + x q := by
      intro p q n
      have al := alpha H n
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at n
      obtain ⟨⟨rp, rq⟩, pq⟩ := n
      linarith only [al, xr, gt p (Ne.symm rp), gt q (Ne.symm rq), hp p q pq]
    by_cases hi : i = r
    · rw [hi] at n3 ⊢; exact withr j k n3
    by_cases hj : j = r
    · rw [hj] at ij jk ⊢
      rw [show ({i, r, k} : Finset (Fin 5)) = {r, i, k} from by
        ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]]
      have := withr i k (by simp [*, Ne.symm])
      linarith only [this]
    by_cases hk' : k = r
    · rw [hk'] at ik jk ⊢
      rw [show ({i, j, r} : Finset (Fin 5)) = {r, i, j} from by
        ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]]
      have := withr i j (by simp [*, Ne.symm])
      linarith only [this]
    by_cases hb : v {i, j, k} ≤ y i + y j + y k
    · linarith only [hb, gt i hi, gt j hj, gt k hk']
    rw [not_le] at hb
    obtain ⟨l, nl⟩ := other5 r i j k hi hj hk' n3
    have := nobig i j k r l nl hb
    have s5 := sum5 nl x
    rw [xs, xr] at s5
    have lr : l ≠ r := by
      intro h
      rw [h] at nl
      simp at nl
    linarith only [this, s5, le l]
  refine ⟨x, Or.inl (Or.inl xcore), univ.erase r, ⟨a, by simp [(Ne.symm ra)]⟩, ?_, ?_⟩
  · have := Finset.sum_erase_add univ x (mem_univ r)
    rw [xs, xr] at this
    have mr : v (univ.erase r) = 1 - m v r := by unfold m; ring
    linarith
  · intro i hi
    exact gt i (mem_erase.1 hi).1

lemma mk_delta (H : Hyp v A) {k a b c d : Fin 5} (hk : k ∈ A.B) (ha : A.a k = a) (hb : A.b k = b)
    (n : [k, a, b, c, d].Nodup) {x : Fin 5 → ℝ} (xc : x c = w v k c - s1 v A k)
    (xd : x d = w v k d - s1 v A k) (xT : x k + x a + x b = v {k, a, b}) (xk : x k ≤ s1 v A k)
    (xa : x a ≤ w v k a - s2 v A k) (xb : x b ≤ w v k b - s2 v A k) : x ∈ Delta v A k := by
  have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
      i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
  refine ⟨fun j jk ja jb => ?_, ?_, xk, by rw [ha]; exact xa, by rw [hb]; exact xb⟩
  · rcases cs k a b c d n j with h | h | h | h | h
    · exact absurd h jk
    · exact absurd (h.trans ha.symm) ja
    · exact absurd (h.trans hb.symm) jb
    · rw [h]; exact xc
    · rw [h]; exact xd
  · have f3e := f3 (v := v) n
    have s1def : s1 v A k = (3 * f v k - s2 v A k) / 2 := rfl
    have s2def : s2 v A k = w v k a + w v k b - v {k, a, b} := by unfold s2; rw [ha, hb]
    rw [sum5 n x]
    linarith only [xc, xd, xT, f3e, s1def, s2def]

lemma sum_delta (H : Hyp v A) {k a b c d : Fin 5} (ha : A.a k = a) (hb : A.b k = b)
    (n : [k, a, b, c, d].Nodup) {x : Fin 5 → ℝ} (xc : x c = w v k c - s1 v A k)
    (xd : x d = w v k d - s1 v A k) (xs : ∑ i, x i = 1) : x k + x a + x b = v {k, a, b} := by
  have f3e := f3 (v := v) n
  have s1def : s1 v A k = (3 * f v k - s2 v A k) / 2 := rfl
  have s2def : s2 v A k = w v k a + w v k b - v {k, a, b} := by unfold s2; rw [ha, hb]
  rw [sum5 n x] at xs
  linarith only [xc, xd, xs, f3e, s1def, s2def]

/-- a point below `s1` at a bad player is in the set or dominated by its arm -/
lemma E1bad (H : Hyp v A) (s : Fin 5 → Fin 5) {y : Fin 5 → ℝ} (yi : y ∈ imputations v)
    (hy : y ∉ K v A s) {k : Fin 5} (hk : k ∈ A.B) (yk : y k < s1 v A k) :
    ∃ x ∈ K v A s, Dominates v x y := by
  have B := H.bad k hk
  obtain ⟨a, ha⟩ : ∃ a, A.a k = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, A.b k = b := ⟨_, rfl⟩
  have nd := B.nd
  rw [ha, hb] at nd
  obtain ⟨c, d, n⟩ := two_more k a b nd
  have n' := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at n'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := n'
  have sk := sb H hk
  have s1def : s1 v A k = (3 * f v k - s2 v A k) / 2 := rfl
  have s2def : s2 v A k = w v k a + w v k b - v {k, a, b} := by unfold s2; rw [ha, hb]
  have s20 := sk.1
  have s2f := sk.2.1
  have fs1 := sk.2.2
  have f3e := f3 (v := v) n
  have ysum := sum5 n y
  rw [yi.1, H.one] at ysum
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have inD : ∀ x : Fin 5 → ℝ, x ∈ Delta v A k → x ∈ K v A s := fun x h =>
    Or.inr ⟨k, hk, Or.inl h⟩
  have inS : ∀ x : Fin 5 → ℝ, x ∈ Sig v A k → x ∈ K v A s := fun x h =>
    Or.inr ⟨k, hk, Or.inr h⟩
  have pairdom : ∀ (x : Fin 5 → ℝ) (i j : Fin 5), i ≠ j → x i + x j ≤ w v i j → y i < x i →
      y j < x j → Dominates v x y := by
    intro x i j ij le gi gj
    refine ⟨{i, j}, ⟨i, by simp⟩, by rw [sum_pair ij]; exact le, fun t ht => ?_⟩
    rcases mem_insert.1 ht with h | h
    · rw [h]; exact gi
    · rw [mem_singleton.1 h]; exact gj
  have mksig : ∀ (t : ℝ), 0 ≤ t → t ≤ s2 v A k → ∀ x : Fin 5 → ℝ, x k = t → x a = w v k a - t →
      x b = w v k b - s2 v A k → x c = w v k c - s1 v A k → x d = w v k d - s1 v A k →
      x ∈ Sig v A k := by
    intro t t0 t1 x xk xa xb xc xd
    refine ⟨t, t0, t1, xk, by rw [ha]; exact xa, by rw [hb]; exact xb, fun j jk ja jb => ?_⟩
    have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
        i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
    rcases cs k a b c d n j with h | h | h | h | h
    · exact absurd h jk
    · exact absurd (h.trans ha.symm) ja
    · exact absurd (h.trans hb.symm) jb
    · rw [h]; exact xc
    · rw [h]; exact xd
  have s21 : s2 v A k < s1 v A k := lt_trans s2f fs1
  have k1a := B.k1w a (Ne.symm n1)
  have k1b := B.k1w b (Ne.symm n2)
  have wa0 := w0 H k a
  have wb0 := w0 H k b
  by_cases hc : y c < w v k c - s1 v A k
  · obtain ⟨x, xk, xa, xb, xc, xd⟩ := point n (s1 v A k) (w v k a - s2 v A k)
      (w v k b - s1 v A k) (w v k c - s1 v A k) (w v k d - s1 v A k)
    have xD : x ∈ Delta v A k := by
      refine mk_delta H hk ha hb n xc xd ?_ (by rw [xk]) (by rw [xa]) (by rw [xb]; linarith)
      rw [xk, xa, xb]; linarith only [s1def, s2def]
    exact ⟨x, inD x xD, pairdom x k c n3 (by rw [xk, xc]; linarith) (by rw [xk]; exact yk)
      (by rw [xc]; exact hc)⟩
  by_cases hd : y d < w v k d - s1 v A k
  · obtain ⟨x, xk, xa, xb, xc, xd⟩ := point n (s1 v A k) (w v k a - s2 v A k)
      (w v k b - s1 v A k) (w v k c - s1 v A k) (w v k d - s1 v A k)
    have xD : x ∈ Delta v A k := by
      refine mk_delta H hk ha hb n xc xd ?_ (by rw [xk]) (by rw [xa]) (by rw [xb]; linarith)
      rw [xk, xa, xb]; linarith only [s1def, s2def]
    exact ⟨x, inD x xD, pairdom x k d n4 (by rw [xk, xd]; linarith) (by rw [xk]; exact yk)
      (by rw [xd]; exact hd)⟩
  rw [not_lt] at hc hd
  have yT : y k + y a + y b ≤ v {k, a, b} := by linarith only [hc, hd, ysum, f3e, s1def, s2def]
  have forced : y k + y a + y b = v {k, a, b} → y c = w v k c - s1 v A k ∧
      y d = w v k d - s1 v A k := fun e => by
    constructor <;> linarith only [e, hc, hd, ysum, f3e, s1def, s2def]
  -- `y` itself on the triangle
  have onD : y k + y a + y b = v {k, a, b} → y a ≤ w v k a - s2 v A k →
      y b ≤ w v k b - s2 v A k → False := fun e p q =>
    hy (inD y (mk_delta H hk ha hb n (forced e).1 (forced e).2 e yk.le p q))
  by_cases hs : y k < s2 v A k
  · by_cases hay : y a < w v k a - y k
    · have mlt : y k < min (s2 v A k) (w v k a - y a) := lt_min hs (by linarith)
      set t := (y k + min (s2 v A k) (w v k a - y a)) / 2 with ht
      have m1 := min_le_left (s2 v A k) (w v k a - y a)
      have m2 := min_le_right (s2 v A k) (w v k a - y a)
      have t1 : y k < t := by rw [ht]; linarith
      have t2 : t < min (s2 v A k) (w v k a - y a) := by rw [ht]; linarith
      obtain ⟨x, xk, xa, xb, xc, xd⟩ := point n t (w v k a - t)
        (w v k b - s2 v A k) (w v k c - s1 v A k) (w v k d - s1 v A k)
      have xS := mksig t (by linarith [y0 k]) (by linarith) x xk xa xb xc xd
      exact ⟨x, inS x xS, pairdom x k a n1 (by rw [xk, xa]; linarith) (by rw [xk]; exact t1)
        (by rw [xa]; linarith)⟩
    rw [not_lt] at hay
    have yb_le : y b ≤ w v k b - s2 v A k := by linarith only [yT, hay, s2def]
    have yb_lt : y b < w v k b - s2 v A k := by
      refine lt_of_le_of_ne yb_le (fun e => hy ?_)
      have eT : y k + y a + y b = v {k, a, b} := by linarith only [yT, hay, e, s2def]
      have ea : y a = w v k a - y k := by linarith only [eT, e, s2def]
      exact inS y (mksig (y k) (y0 k) hs.le y rfl ea e (forced eT).1 (forced eT).2)
    obtain ⟨x, xk, xa, xb, xc, xd⟩ := point n (s2 v A k) (w v k a - s2 v A k)
      (w v k b - s2 v A k) (w v k c - s1 v A k) (w v k d - s1 v A k)
    have xD : x ∈ Delta v A k := by
      refine mk_delta H hk ha hb n xc xd ?_ (by rw [xk]; exact s21.le) (by rw [xa]) (by rw [xb])
      rw [xk, xa, xb]; linarith only [s2def]
    exact ⟨x, inD x xD, pairdom x k b n2 (by rw [xk, xb]; linarith) (by rw [xk]; exact hs)
      (by rw [xb]; exact yb_lt)⟩
  rw [not_lt] at hs
  by_cases hay : y a < w v k a - s2 v A k
  · by_cases hby : y b < w v k b - s2 v A k
    · rcases yT.lt_or_eq with lt | eq
      swap
      · exact (onD eq hay.le hby.le).elim
      have D : 0 < s1 v A k + (w v k a - s2 v A k) + (w v k b - s2 v A k) - (y k + y a + y b) := by
        linarith only [lt, s21, s2def]
      set l := (v {k, a, b} - (y k + y a + y b)) /
        (s1 v A k + (w v k a - s2 v A k) + (w v k b - s2 v A k) - (y k + y a + y b)) with hl
      have l0 : 0 < l := div_pos (by linarith) D
      have l1 : l < 1 := by
        rw [hl, div_lt_one D]; linarith only [s21, s2def]
      have lD : l * (s1 v A k + (w v k a - s2 v A k) + (w v k b - s2 v A k) - (y k + y a + y b))
          = v {k, a, b} - (y k + y a + y b) := by rw [hl]; field_simp
      have go : ∀ p U : ℝ, p < U → p < p + l * (U - p) ∧ p + l * (U - p) ≤ U := by
        intro p U h
        have q := mul_pos l0 (sub_pos.2 h)
        have r := mul_le_of_le_one_left (sub_pos.2 h).le l1.le
        constructor <;> linarith
      obtain ⟨g1, g2⟩ := go _ _ yk
      obtain ⟨a1, a2⟩ := go _ _ hay
      obtain ⟨b1, b2⟩ := go _ _ hby
      obtain ⟨x, xk, xa, xb, xc, xd⟩ := point n (y k + l * (s1 v A k - y k))
        (y a + l * (w v k a - s2 v A k - y a)) (y b + l * (w v k b - s2 v A k - y b))
        (w v k c - s1 v A k) (w v k d - s1 v A k)
      have xT : x k + x a + x b = v {k, a, b} := by
        rw [xk, xa, xb]; linear_combination lD
      have xD : x ∈ Delta v A k :=
        mk_delta H hk ha hb n xc xd xT (by rw [xk]; exact g2) (by rw [xa]; exact a2)
          (by rw [xb]; exact b2)
      refine ⟨x, inD x xD, {k, a, b}, ⟨k, by simp⟩, ?_, fun t ht => ?_⟩
      · rw [sum3 nd]; exact xT.le
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with h | h | h <;> rw [h]
      · rw [xk]; exact g1
      · rw [xa]; exact a1
      · rw [xb]; exact b1
    rw [not_lt] at hby
    have le : y k + y a ≤ w v k a := by linarith only [yT, hby, s2def]
    have lt : y k + y a < w v k a := by
      refine lt_of_le_of_ne le (fun e => ?_)
      have eT : y k + y a + y b = v {k, a, b} := by linarith only [yT, hby, e, s2def]
      exact onD eT hay.le (by linarith only [eT, e, s2def])
    have mlt : y k < min (s1 v A k) (w v k a - y a) := lt_min yk (by linarith)
    have m1 := min_le_left (s1 v A k) (w v k a - y a)
    have m2 := min_le_right (s1 v A k) (w v k a - y a)
    set t := (y k + min (s1 v A k) (w v k a - y a)) / 2 with ht
    have t1 : y k < t := by rw [ht]; linarith
    have t2 : t < min (s1 v A k) (w v k a - y a) := by rw [ht]; linarith
    obtain ⟨x, xk, xa, xb, xc, xd⟩ := point n t (w v k a - t)
      (w v k b - s2 v A k) (w v k c - s1 v A k) (w v k d - s1 v A k)
    have xD : x ∈ Delta v A k := by
      refine mk_delta H hk ha hb n xc xd ?_ (by rw [xk]; linarith) (by rw [xa]; linarith)
        (by rw [xb])
      rw [xk, xa, xb]; linarith only [s2def]
    exact ⟨x, inD x xD, pairdom x k a n1 (by rw [xk, xa]; linarith) (by rw [xk]; exact t1)
      (by rw [xa]; linarith)⟩
  rw [not_lt] at hay
  have le : y k + y b ≤ w v k b := by linarith only [yT, hay, s2def]
  have lt : y k + y b < w v k b := by
    refine lt_of_le_of_ne le (fun e => ?_)
    have eT : y k + y a + y b = v {k, a, b} := by linarith only [yT, hay, e, s2def]
    exact onD eT (by linarith only [eT, e, s2def]) (by linarith only [hs, e])
  have mlt : y k < min (s1 v A k) (w v k b - y b) := lt_min yk (by linarith)
  have m1 := min_le_left (s1 v A k) (w v k b - y b)
  have m2 := min_le_right (s1 v A k) (w v k b - y b)
  set t := (y k + min (s1 v A k) (w v k b - y b)) / 2 with ht
  have t1 : y k < t := by rw [ht]; linarith
  have t2 : t < min (s1 v A k) (w v k b - y b) := by rw [ht]; linarith
  obtain ⟨x, xk, xa, xb, xc, xd⟩ := point n t (w v k a - s2 v A k)
    (w v k b - t) (w v k c - s1 v A k) (w v k d - s1 v A k)
  have xD : x ∈ Delta v A k := by
    refine mk_delta H hk ha hb n xc xd ?_ (by rw [xk]; linarith) (by rw [xa])
      (by rw [xb]; linarith)
    rw [xk, xa, xb]; linarith only [s2def]
  exact ⟨x, inD x xD, pairdom x k b n2 (by rw [xk, xb]; linarith) (by rw [xk]; exact t1)
    (by rw [xb]; linarith)⟩


/-! ### arm points -/

lemma arm_facts (H : Hyp v A) {k a b c d : Fin 5} (hk : k ∈ A.B) (ha : A.a k = a) (hb : A.b k = b)
    (n : [k, a, b, c, d].Nodup) {y : Fin 5 → ℝ} (hy : y ∈ Delta v A k ∨ y ∈ Sig v A k) :
    y c = w v k c - s1 v A k ∧ y d = w v k d - s1 v A k ∧ y k + y a + y b = v {k, a, b} ∧
    y k ≤ s1 v A k ∧ 0 ≤ y k ∧ y b ≤ w v k b - s2 v A k ∧ w v k a - s1 v A k ≤ y a ∧
    w v k b - s1 v A k ≤ y b ∧ y ∈ imputations v := by
  have n' := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at n'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := n'
  have s := sb H hk
  have s1def : s1 v A k = (3 * f v k - s2 v A k) / 2 := rfl
  have s2def : s2 v A k = w v k a + w v k b - v {k, a, b} := by unfold s2; rw [ha, hb]
  have s20 := s.1
  have s2f := s.2.1
  have fs1 := s.2.2
  have f3e := f3 (v := v) n
  have B := H.bad k hk
  have k1a := B.k1w a (Ne.symm n1)
  have k1b := B.k1w b (Ne.symm n2)
  have k1c := B.k1w c (Ne.symm n3)
  have k1d := B.k1w d (Ne.symm n4)
  have core : ∀ (yc : y c = w v k c - s1 v A k) (yd : y d = w v k d - s1 v A k)
      (yT : y k + y a + y b = v {k, a, b}) (yk : y k ≤ s1 v A k) (yk0 : 0 ≤ y k)
      (yb : y b ≤ w v k b - s2 v A k) (ya1 : w v k a - s1 v A k ≤ y a)
      (yb1 : w v k b - s1 v A k ≤ y b), y ∈ imputations v := by
    intro yc yd yT yk yk0 yb ya1 yb1
    refine ⟨?_, fun i => ?_⟩
    · rw [sum5 n y, H.one]; linarith only [yc, yd, yT, f3e, s1def, s2def]
    · rw [H.zero]
      have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
          i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
      rcases cs k a b c d n i with h | h | h | h | h <;> rw [h] <;> linarith
  rcases hy with ⟨h1, h2, h3, h4, h5⟩ | ⟨t, t0, t1, e1, e2, e3, e4⟩
  · rw [ha] at h1 h4
    rw [hb] at h1 h5
    have yc := h1 c (Ne.symm n3) (Ne.symm n6) (Ne.symm n8)
    have yd := h1 d (Ne.symm n4) (Ne.symm n7) (Ne.symm n9)
    have yT := sum_delta H ha hb n yc yd h2
    have p1 : 0 ≤ y k := by linarith only [yT, h4, h5, s2def, s20]
    have p2 : w v k a - s1 v A k ≤ y a := by linarith only [yT, h3, h5, s2def, s2f, fs1]
    have p3 : w v k b - s1 v A k ≤ y b := by linarith only [yT, h3, h4, s2def, s2f, fs1]
    exact ⟨yc, yd, yT, h3, p1, h5, p2, p3, core yc yd yT h3 p1 h5 p2 p3⟩
  · rw [ha] at e2 e4
    rw [hb] at e3 e4
    have yc := e4 c (Ne.symm n3) (Ne.symm n6) (Ne.symm n8)
    have yd := e4 d (Ne.symm n4) (Ne.symm n7) (Ne.symm n9)
    have yT : y k + y a + y b = v {k, a, b} := by linarith only [e1, e2, e3, s2def]
    have p0 : y k ≤ s1 v A k := by linarith only [e1, t1, s2f, fs1]
    have p1 : 0 ≤ y k := by linarith only [e1, t0]
    have p2 : w v k a - s1 v A k ≤ y a := by linarith only [e2, t1, s2f, fs1]
    have p3 : w v k b - s1 v A k ≤ y b := by linarith only [e3, s2f, fs1]
    exact ⟨yc, yd, yT, p0, p1, e3.le, p2, p3, core yc yd yT p0 p1 e3.le p2 p3⟩

/-- what an arm point gives to the other players -/
lemma arm_ge (H : Hyp v A) {k j : Fin 5} (hk : k ∈ A.B) (jk : j ≠ k) {x : Fin 5 → ℝ}
    (hx : x ∈ Delta v A k ∨ x ∈ Sig v A k) :
    w v k j - s1 v A k ≤ x j ∧ x k ≤ s1 v A k ∧ x ∈ imputations v := by
  obtain ⟨a, ha⟩ : ∃ a, A.a k = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, A.b k = b := ⟨_, rfl⟩
  have nd := (H.bad k hk).nd
  rw [ha, hb] at nd
  obtain ⟨c, d, n⟩ := two_more k a b nd
  obtain ⟨xc, xd, -, xk, -, -, xa, xb, xi⟩ := arm_facts H hk ha hb n hx
  have cs : ∀ k a b c d : Fin 5, [k, a, b, c, d].Nodup → ∀ i,
      i = k ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide
  refine ⟨?_, xk, xi⟩
  rcases cs k a b c d n j with h | h | h | h | h
  · exact absurd h jk
  · rw [h]; exact xa
  · rw [h]; exact xb
  · rw [h]; exact xc.ge
  · rw [h]; exact xd.ge

/-! ### Theorem M5-arm -/

lemma good_imp (H : Hyp v A) (s : Fin 5 → Fin 5) (hs : ∀ k, s k ≠ k) {x : Fin 5 → ℝ}
    (hx : x ∈ Good v A s) : x ∈ imputations v := by
  rcases hx with hx | ⟨h, hg, hx⟩
  · exact hx.1
  · exact seg_imp H hg (hs h).symm hx

lemma internalK (H : Hyp v A) (s : Fin 5 → Fin 5) (hs : ∀ k, s k ≠ k) {x y : Fin 5 → ℝ}
    (hx : x ∈ K v A s) (hy : y ∈ K v A s) : ¬ Dominates v x y := by
  have xi : x ∈ imputations v := by
    rcases hx with hx | ⟨k, hk, hx⟩
    · exact good_imp H s hs hx
    · obtain ⟨j, jk⟩ : ∃ j : Fin 5, j ≠ k := exists_ne k
      exact (arm_ge H hk jk hx).2.2
  rcases hy with hy | ⟨k, hk, hy⟩
  · rcases hx with hx | ⟨k, hk, hx⟩
    · exact internalG H s hs hx hy
    · rcases hy with hy | ⟨h, hg, hy⟩
      · exact fun ⟨S, ne, le, gt⟩ =>
          absurd (lt_of_le_of_lt (hy.2 S) (sum_lt ne gt)) (not_lt.2 le)
      · rintro ⟨S, ne, le, gt⟩
        have yi := seg_imp H hg (hs h).symm hy
        obtain ⟨j, jk⟩ : ∃ j : Fin 5, j ≠ k := exists_ne k
        exact internalS H s hk hg (hs h).symm hy xi yi (arm_ge H hk jk hx).2.1
          (fun j jk => (arm_ge H hk jk hx).1) S ne le gt
  · rintro ⟨S, ne, le, gt⟩
    obtain ⟨a, ha⟩ : ∃ a, A.a k = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, A.b k = b := ⟨_, rfl⟩
    have nd := (H.bad k hk).nd
    rw [ha, hb] at nd
    obtain ⟨c, d, n⟩ := two_more k a b nd
    have n' := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n'
    obtain ⟨⟨n1, n2, n3, n4⟩, -⟩ := n'
    obtain ⟨yc, yd, yT, yk, yk0, yb, ya, yb1, yi⟩ := arm_facts H hk ha hb n hy
    have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
    have ys : y k + y a + y b + y c + y d = 1 := by rw [← sum5 n y, yi.1, H.one]
    have xcase : (x c = w v k c - s1 v A k ∧ x d = w v k d - s1 v A k ∧
        x b ≤ w v k b - s2 v A k) ∨ s1 v A k ≤ x k := by
      have sk := sb H hk
      have other : ∀ h, h ∉ A.B → ∀ z : Fin 5 → ℝ, z ∈ core v → s1 v A k ≤ z k :=
        fun _ _ z hz => core_s1 H hk hz
      rcases hx with (hx | ⟨h, hg, hx⟩) | ⟨k', hk', hx⟩
      · exact Or.inr (core_s1 H hk hx)
      · have hhk : h ≠ k := fun e => hg (e ▸ hk)
        have ge := seg_ge hx hhk.symm
        have ap := core_s1 H hk (H.good h hg)
        simp only [apex, if_neg hhk.symm] at ap
        exact Or.inr (le_trans ap ge)
      · by_cases e : k' = k
        · rw [e] at hx
          obtain ⟨xc, xd, -, -, -, xb, -, -, -⟩ := arm_facts H hk ha hb n hx
          exact Or.inl ⟨xc, xd, xb⟩
        · have ge := (arm_ge H hk' (Ne.symm e) hx).1
          have := H.x k' k hk' hk e
          exact Or.inr (by linarith)
    rcases hy with hy | hy
    · have yaD := hy.2.2.2.1
      rw [ha] at yaD
      exact armDelta H s hk ha hb n yc yd yT yk yk0 yb ya yb1 yaD ys y0 xi xcase S ne le gt
    · obtain ⟨t, t0, t1, e1, e2, e3, -⟩ := hy
      rw [ha] at e2
      rw [hb] at e3
      exact armSig H s hk ha hb n yc yd yT yk yk0 yb ya yb1 (by rw [e1]; exact e2) e3
        (by rw [e1]; exact t1) ys y0 xi xcase S ne le gt

theorem stableArm (H : Hyp v A) (s : Fin 5 → Fin 5) (hs : ∀ k, s k ≠ k) :
    IsStable v (K v A s) := by
  have sub : K v A s ⊆ imputations v := by
    rintro x (hx | ⟨k, hk, hx⟩)
    · exact good_imp H s hs hx
    · obtain ⟨j, jk⟩ : ∃ j : Fin 5, j ≠ k := exists_ne k
      exact (arm_ge H hk jk hx).2.2
  refine ⟨sub, fun y yi => ⟨fun hy => ?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, hd⟩
    exact internalK H s hs hx hy hd
  · by_contra hy
    apply h
    by_cases g : ∃ k, k ∉ A.B ∧ y k < f v k
    · obtain ⟨k, hg, hk⟩ := g
      exact E1 H s hs yi hy hg hk
    by_cases bd : ∃ k, k ∈ A.B ∧ y k < s1 v A k
    · obtain ⟨k, hb, hk⟩ := bd
      exact E1bad H s yi hy hb hk
    have hk : ∀ k, z v A k ≤ y k := fun k => by
      by_cases hb : k ∈ A.B
      · rw [z_bad hb]; exact not_lt.1 (fun h => bd ⟨k, hb, h⟩)
      · rw [z_good hb]; exact not_lt.1 (fun h => g ⟨k, hb, h⟩)
    by_cases h2 : ∃ a b : Fin 5, a ≠ b ∧ y a + y b < w v a b
    · obtain ⟨a, b, ab, hv⟩ := h2
      exact E2 H s yi hk ab hv
    have hp : ∀ a b : Fin 5, a ≠ b → w v a b ≤ y a + y b :=
      fun a b ab => not_lt.1 (fun h => h2 ⟨a, b, ab, h⟩)
    by_cases h3 : ∃ a b c d e : Fin 5, [a, b, c, d, e].Nodup ∧ y a + y b + y c < v {a, b, c} ∧
        1 ≤ v {a, b, c} + m v d + m v e
    · obtain ⟨a, b, c, d, e, n, hv, big⟩ := h3
      exact E4 H s yi hk hp n hv big
    exact E3 H s yi hy hk hp (fun i j k d e n hv =>
      not_le.1 (fun big => h3 ⟨i, j, k, d, e, n, hv, big⟩))

theorem solvableArm (H : Hyp v A) : Solvable v := by
  have h : ∀ k : Fin 5, k + 1 ≠ k := by decide
  exact ⟨_, stableArm H (fun k => k + 1) h⟩

#print axioms stableArm

end VNM.Arm
