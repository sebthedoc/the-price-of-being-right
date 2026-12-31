import M5

/-!
Theorem M5' with players with `f k <= 0` allowed (RULE s.50, `results/EXISTENCE.md` Appendix HH):
core plus the segments of the players with `f k > 0` is stable. `p k = max (f k) 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace VNM.M5Q

open VNM.M5 (w m f Seg W sum5 f3 ws three_more two_more four_more sum3 card_cases seg_get seg_ge seg_k
  core_pair sum_lt p fp p_of)

variable {v : Finset (Fin 5) → ℝ}

/-- the apex of player `k`: `k` gets `f k`, every other `j` gets `w k j - f k` -/
noncomputable def apex (v : Finset (Fin 5) → ℝ) (k : Fin 5) : Fin 5 → ℝ :=
  fun i => if i = k then f v k else w v k i - f v k

/-- The hypotheses of s.50. `m i = 1 - v(N - i)`, `f k = (sum_j w kj - 1) / 3`, `p k = max (f k) 0`. -/
structure Hyp (v : Finset (Fin 5) → ℝ) : Prop where
  sa : Superadditive v
  zero : ZeroNormalised v
  one : v univ = 1
  ac : ∀ k, 0 < f v k → apex v k ∈ core v
  h5p : ∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ w v a b + w v a c - p v a
  h1 : ∀ a b : Fin 5, a ≠ b → w v a b ≤ m v a + p v b
  h2 : ∀ a b i j k : Fin 5, [a, b, i, j, k].Nodup → 1 - w v a b ≤ m v i + m v j + m v k
  h3 : ∀ a b i j k : Fin 5, [a, b, i, j, k].Nodup → w v j k + w v a i + w v a b ≤ 1 + p v a
  h6 : ∀ a b : Fin 5, a ≠ b → p v a ≤ w v a b
  pm : ∀ a, p v a ≤ m v a
  h7 : ∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup →
    1 - max (v {c, d, e}) ((w v c d + w v c e + w v d e) / 2) ≤ m v a + m v b
  c1 : ∀ i j k d e : Fin 5, [i, j, k, d, e].Nodup → v {i, j, k} + w v d i + w v e j ≤ 1 + w v i j
  c2 : ∀ i j k d e : Fin 5, [i, j, k, d, e].Nodup → v {i, j, k} + w v d i + 2 * p v e ≤ 1 + w v e i
  c6 : ∀ i j k d e : Fin 5, [i, j, k, d, e].Nodup →
    (v {i, j, k} + w v d i + w v e i - 1) / 2 + (v {i, j, k} + w v d j + w v e j - 1) / 2 ≤ w v i j
  h8 : ∀ a b i j k : Fin 5, [a, b, i, j, k].Nodup → f v a ≤ 0 → f v b ≤ 0 →
    w v i j + w v i k + w v j k ≤ 2 * (1 - w v a b)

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

/-! ### what the hypotheses give -/

lemma H6 (H : Hyp v) {k j : Fin 5} (kj : k ≠ j) : p v k ≤ w v k j := H.h6 k j kj

/-- H5p -/
lemma H5' (H : Hyp v) {k a b : Fin 5} (n : [k, a, b].Nodup) :
    v {k, a, b} ≤ w v k a + w v k b - p v k := H.h5p k a b n

lemma p0 (k : Fin 5) : (0 : ℝ) ≤ p v k := le_max_right _ _


lemma core_nn {x : Fin 5 → ℝ} (H : Hyp v) (hx : x ∈ core v) : ∀ i, 0 ≤ x i := by
  intro i; have := hx.1.2 i; rwa [H.zero] at this

lemma core_m (H : Hyp v) {x : Fin 5 → ℝ} (hx : x ∈ core v) (r : Fin 5) : x r ≤ m v r := by
  have h1 := hx.2 (univ.erase r)
  have h2 := Finset.sum_erase_add univ x (mem_univ r)
  rw [hx.1.1, H.one] at h2
  unfold m; linarith

lemma L2c (H : Hyp v) {x : Fin 5 → ℝ} (hx : x ∈ core v) (k : Fin 5) : f v k ≤ x k := by
  obtain ⟨a, b, c, d, n⟩ := four_more k
  have e := f3 (v := v) n
  have s := sum5 n x
  rw [hx.1.1, H.one] at s
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  obtain ⟨⟨ka, kb, kc, kd, -⟩, -⟩ := n
  linarith [core_pair hx ka, core_pair hx kb, core_pair hx kc, core_pair hx kd]

lemma h1 (H : Hyp v) {a b : Fin 5} (ab : a ≠ b) : w v a b ≤ m v a + p v b := H.h1 a b ab

lemma L1 (H : Hyp v) (k : Fin 5) : f v k ≤ m v k := (fp k).trans (H.pm k)

lemma L0 (H : Hyp v) {h k : Fin 5} (hk : h ≠ k) (hf : 0 < f v h) : f v h + f v k ≤ w v h k := by
  have := L2c H (H.ac h hf) k
  simp only [apex, if_neg hk.symm] at this
  linarith

lemma pp (H : Hyp v) {a b : Fin 5} (ab : a ≠ b) : p v a + p v b ≤ w v a b := by
  by_cases ha : 0 < f v a
  · by_cases hb : 0 < f v b
    · rw [p_of ha.le, p_of hb.le]; exact L0 H ab ha
    · have e : p v b = 0 := max_eq_right (not_lt.1 hb)
      rw [e, add_zero]; exact H.h6 a b ab
  · have e : p v a = 0 := max_eq_right (not_lt.1 ha)
    have := H.h6 b a ab.symm
    rw [ws (v := v) b a] at this
    rw [e, zero_add]; exact this

lemma L3m (H : Hyp v) {a b : Fin 5} (ab : a ≠ b) : w v a b ≤ m v a + m v b := by
  linarith [h1 H ab, H.pm b]

lemma L3T (H : Hyp v) {a b i j k : Fin 5} (n : [a, b, i, j, k].Nodup) :
    w v i j + w v i k + w v j k ≤ 2 * (1 - w v a b) := by
  have key : ∀ a b : Fin 5, [a, b, i, j, k].Nodup → 0 < f v a →
      w v i j + w v i k + w v j k ≤ 2 * (1 - w v a b) := by
    intro a b n hf
    have n2 : [a, b, j, i, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have n3 : [a, b, k, i, j].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have n4 : [a, i, j, k, b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have q1 := H.h3 a b i j k n
    have q2 := H.h3 a b j i k n2
    have q3 := H.h3 a b k i j n3
    rw [p_of hf.le] at q1 q2 q3
    have e := f3 (v := v) n4
    linarith
  by_cases ha : 0 < f v a
  · exact key a b n ha
  by_cases hb : 0 < f v b
  · have n' : [b, a, i, j, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    rw [ws (v := v) a b]; exact key b a n' hb
  exact H.h8 a b i j k n (not_lt.1 ha) (not_lt.1 hb)

/-- (α) -/
lemma alpha (H : Hyp v) {a b c : Fin 5} (n : [a, b, c].Nodup) : v {a, b, c} ≤ m v a + w v b c := by
  have nb : [b, a, c].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  have h := H5' H nb
  have e : ({b, a, c} : Finset (Fin 5)) = {a, b, c} := by
    ext; simp only [mem_insert, mem_singleton]; tauto
  rw [e, ws (v := v) b a] at h
  linarith [h1 H (a := a) (b := b) n.1.1]

lemma sup32 (H : Hyp v) {a b c d e : Fin 5} (n : [a, b, c, d, e].Nodup) :
    v {a, b, c} + w v d e ≤ 1 := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  have hd : Disjoint ({a, b, c} : Finset (Fin 5)) {d, e} := by
    rw [Finset.disjoint_left]
    intro t ht
    simp only [mem_insert, mem_singleton] at ht ⊢
    rcases ht with rfl | rfl | rfl <;> tauto
  have h := (H.sa _ _ hd).trans (mono H ⟨a, by simp⟩ (subset_univ _))
  rwa [H.one] at h

/-- two triples that share one player -/
lemma share (H : Hyp v) {k a b c d : Fin 5} (n : [k, a, b, c, d].Nodup) :
    v {k, a, b} + v {k, c, d} ≤ 1 + f v k := by
  have e := f3 (v := v) n
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  have x := H5' H (k := k) (a := a) (b := b) (by simp [*])
  have y := H5' H (k := k) (a := c) (b := d) (by simp [*])
  linarith [fp (v := v) k]

lemma H3f (H : Hyp v) {k i j a b : Fin 5} (h : [k, i, j, a, b].Nodup) (hf : 0 < f v k) :
    w v i j ≤ w v k i + w v k j - 2 * f v k := by
  have h' : [k, a, b, i, j].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢; tauto
  have h1 := H.h3 k a b i j h'
  rw [p_of hf.le] at h1
  rw [ws (v := v) k b] at h1
  have h2 := f3 (v := v) h
  rw [ws (v := v) k b] at h2
  linarith

/-! ### membership in the core -/

lemma mk_core (H : Hyp v) {x : Fin 5 → ℝ} (hs : ∑ i, x i = 1) (h0 : ∀ i, 0 ≤ x i)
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

lemma mk_core5 (H : Hyp v) {a b c d e : Fin 5} (n : [a, b, c, d, e].Nodup) (x : Fin 5 → ℝ)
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
      have := H6 H (Ne.symm hi)
      linarith [fp (v := v) k]

lemma seg_pair (H : Hyp v) {x : Fin 5 → ℝ} {k q i j : Fin 5} (hf : 0 < f v k)
    (hx : x ∈ Seg v k q) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : w v i j ≤ x i + x j := by
  have h3 : ∀ k i j : Fin 5, k ≠ i → k ≠ j → i ≠ j → ∃ a b : Fin 5, [k, i, j, a, b].Nodup := by
    decide
  obtain ⟨a, b, n⟩ := h3 k i j (Ne.symm ik) (Ne.symm jk) ij
  have := H3f H n hf
  have := seg_ge hx ik
  have := seg_ge hx jk
  linarith

/-! ### internal stability -/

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
      have := L0 H hk hfh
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
        have h5 := H5' H n3
        rw [p_of hf.le] at h5
        have n3' := n3
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
          and_true, List.nodup_nil] at n3'
        obtain ⟨⟨ki, kj⟩, ij⟩ := n3'
        have xk : ∀ p : Fin 5, p ≠ k → (∀ h, x ∈ Seg v h (s h) → 0 < f v h → h ≠ p) →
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
      have := (H.ac k hf).2 {a, b, c}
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
      have := VNM.M5Q.h1 H rk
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
    have h1' := VNM.M5Q.h1 H rk.symm
    rw [ws (v := v)] at h1'
    have := VNM.M5Q.h1 H rk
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

set_option maxHeartbeats 4000000 in
lemma E2 (H : Hyp v) (s : Fin 5 → Fin 5) {y : Fin 5 → ℝ} (yi : y ∈ imputations v)
    (hk : ∀ k, f v k ≤ y k) {a b : Fin 5} (ab : a ≠ b) (hv : y a + y b < w v a b) :
    ∃ x ∈ W v s, Dominates v x y := by
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have yp : ∀ i, p v i ≤ y i := fun i => max_le (hk i) (y0 i)
  have ya : y a < m v a := by linarith [h1 H ab, yp b]
  have yb : y b < m v b := by
    have := h1 H (Ne.symm ab)
    rw [ws (v := v) b a] at this
    linarith [yp a]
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
  have fa : p v a ≤ xa := le_trans (yp a) xa1.le
  have fb : p v b ≤ xb := le_trans (yp b) xb1.le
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
  have F10 : 3*f v a + 1 = w v a b + w v a c + w v a d + w v a e := by
    have h := f3 (v := v) (k := a) (a := b) (b := c) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F12 : f v a ≤ p v a := by
    have h := fp (v := v) a
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F15 : p v a ≤ w v a c := by
    have h := H6 H (k := a) (j := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F18 : 3*f v b + 1 = w v a b + w v b c + w v b d + w v b e := by
    have h := f3 (v := v) (k := b) (a := a) (b := c) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F20 : f v b ≤ p v b := by
    have h := fp (v := v) b
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F25 : p v b ≤ w v b e := by
    have h := H6 H (k := b) (j := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F26 : 3*f v c + 1 = w v a c + w v b c + w v c d + w v c e := by
    have h := f3 (v := v) (k := c) (a := a) (b := b) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F27 : 0 ≤ p v c := by
    have h := p0 (v := v) c
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F28 : f v c ≤ p v c := by
    have h := fp (v := v) c
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F32 : p v c ≤ w v c d := by
    have h := H6 H (k := c) (j := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F33 : p v c ≤ w v c e := by
    have h := H6 H (k := c) (j := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F34 : 3*f v d + 1 = w v a d + w v b d + w v c d + w v d e := by
    have h := f3 (v := v) (k := d) (a := a) (b := b) (c := c) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F35 : 0 ≤ p v d := by
    have h := p0 (v := v) d
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F36 : f v d ≤ p v d := by
    have h := fp (v := v) d
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F40 : p v d ≤ w v c d := by
    have h := H6 H (k := d) (j := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F41 : p v d ≤ w v d e := by
    have h := H6 H (k := d) (j := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F42 : 3*f v e + 1 = w v a e + w v b e + w v c e + w v d e := by
    have h := f3 (v := v) (k := e) (a := a) (b := b) (c := c) (d := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F43 : 0 ≤ p v e := by
    have h := p0 (v := v) e
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F44 : f v e ≤ p v e := by
    have h := fp (v := v) e
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F48 : p v e ≤ w v c e := by
    have h := H6 H (k := e) (j := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F49 : p v e ≤ w v d e := by
    have h := H6 H (k := e) (j := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F51 : p v a + p v c ≤ w v a c := by
    have h := pp H (a := a) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F52 : p v a + p v d ≤ w v a d := by
    have h := pp H (a := a) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F53 : p v a + p v e ≤ w v a e := by
    have h := pp H (a := a) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F54 : p v b + p v c ≤ w v b c := by
    have h := pp H (a := b) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F55 : p v b + p v d ≤ w v b d := by
    have h := pp H (a := b) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F56 : p v b + p v e ≤ w v b e := by
    have h := pp H (a := b) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F57 : p v c + p v d ≤ w v c d := by
    have h := pp H (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F58 : p v c + p v e ≤ w v c e := by
    have h := pp H (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F59 : p v d + p v e ≤ w v d e := by
    have h := pp H (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F60 : v {a, b, c} ≤ w v a b + w v a c - p v a := by
    have h := H5' H (k := a) (a := b) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F62 : v {a, b, c} ≤ w v a b + w v b c - p v b := by
    have h := H5' H (k := b) (a := a) (b := c) (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F64 : v {a, b, c} ≤ w v a c + w v b c - p v c := by
    have h := H5' H (k := c) (a := a) (b := b) (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F65 : v {a, b, c} ≤ m v c + w v a b := by
    have h := alpha H (a := c) (b := a) (c := b) (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F67 : v {a, b, d} ≤ w v a b + w v a d - p v a := by
    have h := H5' H (k := a) (a := b) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F69 : v {a, b, d} ≤ w v a b + w v b d - p v b := by
    have h := H5' H (k := b) (a := a) (b := d) (by simp [*])
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F71 : v {a, b, d} ≤ w v a d + w v b d - p v d := by
    have h := H5' H (k := d) (a := a) (b := b) (by simp [*])
    try rw [show ({d, a, b} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F72 : v {a, b, d} ≤ m v d + w v a b := by
    have h := alpha H (a := d) (b := a) (c := b) (by simp [*])
    try rw [show ({d, a, b} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F74 : v {a, b, e} ≤ w v a b + w v a e - p v a := by
    have h := H5' H (k := a) (a := b) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F76 : v {a, b, e} ≤ w v a b + w v b e - p v b := by
    have h := H5' H (k := b) (a := a) (b := e) (by simp [*])
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F78 : v {a, b, e} ≤ w v a e + w v b e - p v e := by
    have h := H5' H (k := e) (a := a) (b := b) (by simp [*])
    try rw [show ({e, a, b} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F81 : v {a, c, d} ≤ w v a c + w v a d - p v a := by
    have h := H5' H (k := a) (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F83 : v {a, c, d} ≤ w v a c + w v c d - p v c := by
    have h := H5' H (k := c) (a := a) (b := d) (by simp [*])
    try rw [show ({c, a, d} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F85 : v {a, c, d} ≤ w v a d + w v c d - p v d := by
    have h := H5' H (k := d) (a := a) (b := c) (by simp [*])
    try rw [show ({d, a, c} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F87 : v {a, c, d} + w v b e ≤ 1 := by
    have h := sup32 H (a := a) (b := c) (c := d) (d := b) (e := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F88 : v {a, c, e} ≤ w v a c + w v a e - p v a := by
    have h := H5' H (k := a) (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F90 : v {a, c, e} ≤ w v a c + w v c e - p v c := by
    have h := H5' H (k := c) (a := a) (b := e) (by simp [*])
    try rw [show ({c, a, e} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F91 : v {a, c, e} ≤ m v c + w v a e := by
    have h := alpha H (a := c) (b := a) (c := e) (by simp [*])
    try rw [show ({c, a, e} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F92 : v {a, c, e} ≤ w v a e + w v c e - p v e := by
    have h := H5' H (k := e) (a := a) (b := c) (by simp [*])
    try rw [show ({e, a, c} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F93 : v {a, c, e} ≤ m v e + w v a c := by
    have h := alpha H (a := e) (b := a) (c := c) (by simp [*])
    try rw [show ({e, a, c} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F95 : v {a, d, e} ≤ w v a d + w v a e - p v a := by
    have h := H5' H (k := a) (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F97 : v {a, d, e} ≤ w v a d + w v d e - p v d := by
    have h := H5' H (k := d) (a := a) (b := e) (by simp [*])
    try rw [show ({d, a, e} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F98 : v {a, d, e} ≤ m v d + w v a e := by
    have h := alpha H (a := d) (b := a) (c := e) (by simp [*])
    try rw [show ({d, a, e} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F99 : v {a, d, e} ≤ w v a e + w v d e - p v e := by
    have h := H5' H (k := e) (a := a) (b := d) (by simp [*])
    try rw [show ({e, a, d} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F100 : v {a, d, e} ≤ m v e + w v a d := by
    have h := alpha H (a := e) (b := a) (c := d) (by simp [*])
    try rw [show ({e, a, d} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F101 : v {a, d, e} + w v b c ≤ 1 := by
    have h := sup32 H (a := a) (b := d) (c := e) (d := b) (e := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F102 : v {b, c, d} ≤ w v b c + w v b d - p v b := by
    have h := H5' H (k := b) (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F104 : v {b, c, d} ≤ w v b c + w v c d - p v c := by
    have h := H5' H (k := c) (a := b) (b := d) (by simp [*])
    try rw [show ({c, b, d} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F105 : v {b, c, d} ≤ m v c + w v b d := by
    have h := alpha H (a := c) (b := b) (c := d) (by simp [*])
    try rw [show ({c, b, d} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F106 : v {b, c, d} ≤ w v b d + w v c d - p v d := by
    have h := H5' H (k := d) (a := b) (b := c) (by simp [*])
    try rw [show ({d, b, c} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F107 : v {b, c, d} ≤ m v d + w v b c := by
    have h := alpha H (a := d) (b := b) (c := c) (by simp [*])
    try rw [show ({d, b, c} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F108 : v {b, c, d} + w v a e ≤ 1 := by
    have h := sup32 H (a := b) (b := c) (c := d) (d := a) (e := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F109 : v {b, c, e} ≤ w v b c + w v b e - p v b := by
    have h := H5' H (k := b) (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F111 : v {b, c, e} ≤ w v b c + w v c e - p v c := by
    have h := H5' H (k := c) (a := b) (b := e) (by simp [*])
    try rw [show ({c, b, e} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F112 : v {b, c, e} ≤ m v c + w v b e := by
    have h := alpha H (a := c) (b := b) (c := e) (by simp [*])
    try rw [show ({c, b, e} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F113 : v {b, c, e} ≤ w v b e + w v c e - p v e := by
    have h := H5' H (k := e) (a := b) (b := c) (by simp [*])
    try rw [show ({e, b, c} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F116 : v {b, d, e} ≤ w v b d + w v b e - p v b := by
    have h := H5' H (k := b) (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F118 : v {b, d, e} ≤ w v b d + w v d e - p v d := by
    have h := H5' H (k := d) (a := b) (b := e) (by simp [*])
    try rw [show ({d, b, e} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F119 : v {b, d, e} ≤ m v d + w v b e := by
    have h := alpha H (a := d) (b := b) (c := e) (by simp [*])
    try rw [show ({d, b, e} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F120 : v {b, d, e} ≤ w v b e + w v d e - p v e := by
    have h := H5' H (k := e) (a := b) (b := d) (by simp [*])
    try rw [show ({e, b, d} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F121 : v {b, d, e} ≤ m v e + w v b d := by
    have h := alpha H (a := e) (b := b) (c := d) (by simp [*])
    try rw [show ({e, b, d} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F136 : 1 ≤ w v a b + m v c + m v d + m v e := by
    have h := H.h2 a b c d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F137 : w v c d + w v c e + w v d e + 2*w v a b ≤ 2 := by
    have h := L3T H (a := a) (b := b) (i := c) (j := d) (k := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F139 : w v a c ≤ m v c + p v a := by
    have h := h1 H (a := c) (b := a) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F147 : w v a d ≤ m v d + p v a := by
    have h := h1 H (a := d) (b := a) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F155 : w v a e ≤ m v e + p v a := by
    have h := h1 H (a := e) (b := a) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F163 : w v b c ≤ m v c + p v b := by
    have h := h1 H (a := c) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F171 : w v b d ≤ m v d + p v b := by
    have h := h1 H (a := d) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F174 : w v b d + w v a e ≤ 1 := by
    have h := two_le H (a := b) (b := d) (c := a) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F179 : w v b e ≤ m v e + p v b := by
    have h := h1 H (a := e) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F186 : w v c d ≤ m v c + p v d := by
    have h := h1 H (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F187 : w v c d ≤ m v d + p v c := by
    have h := h1 H (a := d) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F189 : w v c d + w v a b ≤ 1 := by
    have h := two_le H (a := c) (b := d) (c := a) (d := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F194 : w v c e ≤ m v c + p v e := by
    have h := h1 H (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F195 : w v c e ≤ m v e + p v c := by
    have h := h1 H (a := e) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F196 : w v c e ≤ m v c + m v e := by
    have h := L3m H (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F197 : w v c e + w v a b ≤ 1 := by
    have h := two_le H (a := c) (b := e) (c := a) (d := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F202 : w v d e ≤ m v d + p v e := by
    have h := h1 H (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F203 : w v d e ≤ m v e + p v d := by
    have h := h1 H (a := e) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F204 : w v d e ≤ m v d + m v e := by
    have h := L3m H (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F211 : w v b c + w v a d + w v a e ≤ 1 + p v a := by
    have h := H.h3 a e d b c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F213 : w v b d + w v a c + w v a e ≤ 1 + p v a := by
    have h := H.h3 a e c b d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F215 : w v b e + w v a c + w v a d ≤ 1 + p v a := by
    have h := H.h3 a d c b e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F217 : w v c d + w v a b + w v a e ≤ 1 + p v a := by
    have h := H.h3 a e b c d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F219 : w v c e + w v a b + w v a d ≤ 1 + p v a := by
    have h := H.h3 a d b c e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F221 : w v d e + w v a b + w v a c ≤ 1 + p v a := by
    have h := H.h3 a c b d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F223 : w v a c + w v b d + w v b e ≤ 1 + p v b := by
    have h := H.h3 b e d a c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F225 : w v a d + w v b c + w v b e ≤ 1 + p v b := by
    have h := H.h3 b e c a d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F227 : w v a e + w v b c + w v b d ≤ 1 + p v b := by
    have h := H.h3 b d c a e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F229 : w v c d + w v a b + w v b e ≤ 1 + p v b := by
    have h := H.h3 b e a c d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F231 : w v c e + w v a b + w v b d ≤ 1 + p v b := by
    have h := H.h3 b d a c e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F233 : w v d e + w v a b + w v b c ≤ 1 + p v b := by
    have h := H.h3 b c a d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F235 : w v a b + w v c d + w v c e ≤ 1 + p v c := by
    have h := H.h3 c e d a b (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F237 : w v a d + w v b c + w v c e ≤ 1 + p v c := by
    have h := H.h3 c e b a d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F239 : w v a e + w v b c + w v c d ≤ 1 + p v c := by
    have h := H.h3 c d b a e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F241 : w v b d + w v a c + w v c e ≤ 1 + p v c := by
    have h := H.h3 c e a b d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F243 : w v b e + w v a c + w v c d ≤ 1 + p v c := by
    have h := H.h3 c d a b e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F245 : w v d e + w v a c + w v b c ≤ 1 + p v c := by
    have h := H.h3 c b a d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F247 : w v a b + w v c d + w v d e ≤ 1 + p v d := by
    have h := H.h3 d e c a b (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F249 : w v a c + w v b d + w v d e ≤ 1 + p v d := by
    have h := H.h3 d e b a c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F251 : w v a e + w v b d + w v c d ≤ 1 + p v d := by
    have h := H.h3 d c b a e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F255 : w v b e + w v a d + w v c d ≤ 1 + p v d := by
    have h := H.h3 d c a b e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F257 : w v c e + w v a d + w v b d ≤ 1 + p v d := by
    have h := H.h3 d b a c e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F259 : w v a b + w v c e + w v d e ≤ 1 + p v e := by
    have h := H.h3 e d c a b (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F261 : w v a c + w v b e + w v d e ≤ 1 + p v e := by
    have h := H.h3 e d b a c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F263 : w v a d + w v b e + w v c e ≤ 1 + p v e := by
    have h := H.h3 e c b a d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F265 : w v b c + w v a e + w v d e ≤ 1 + p v e := by
    have h := H.h3 e d a b c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F269 : w v c d + w v a e + w v b e ≤ 1 + p v e := by
    have h := H.h3 e b a c d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F270 : v {a, b, c} + w v a d + w v b e ≤ 1 + w v a b := by
    have h := H.c1 a b c d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F272 : v {a, b, c} + w v b d + w v a e ≤ 1 + w v a b := by
    have h := H.c1 b a c d e (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F276 : v {a, b, d} + w v a c + w v b e ≤ 1 + w v a b := by
    have h := H.c1 a b d c e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F278 : v {a, b, d} + w v b c + w v a e ≤ 1 + w v a b := by
    have h := H.c1 b a d c e (by simp [*])
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F282 : v {a, b, e} + w v a c + w v b d ≤ 1 + w v a b := by
    have h := H.c1 a b e c d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F284 : v {a, b, e} + w v b c + w v a d ≤ 1 + w v a b := by
    have h := H.c1 b a e c d (by simp [*])
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F288 : v {a, c, d} + w v a b + w v c e ≤ 1 + w v a c := by
    have h := H.c1 a c d b e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F289 : v {a, c, d} + w v a b + w v d e ≤ 1 + w v a d := by
    have h := H.c1 a d c b e (by simp [*])
    try rw [show ({a, d, c} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F291 : v {a, c, d} + w v b c + w v d e ≤ 1 + w v c d := by
    have h := H.c1 c d a b e (by simp [*])
    try rw [show ({c, d, a} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F294 : v {a, c, e} + w v a b + w v c d ≤ 1 + w v a c := by
    have h := H.c1 a c e b d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F295 : v {a, c, e} + w v a b + w v d e ≤ 1 + w v a e := by
    have h := H.c1 a e c b d (by simp [*])
    try rw [show ({a, e, c} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F300 : v {a, d, e} + w v a b + w v c d ≤ 1 + w v a d := by
    have h := H.c1 a d e b c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F301 : v {a, d, e} + w v a b + w v c e ≤ 1 + w v a e := by
    have h := H.c1 a e d b c (by simp [*])
    try rw [show ({a, e, d} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F302 : v {a, d, e} + w v b d + w v a c ≤ 1 + w v a d := by
    have h := H.c1 d a e b c (by simp [*])
    try rw [show ({d, a, e} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F303 : v {a, d, e} + w v b d + w v c e ≤ 1 + w v d e := by
    have h := H.c1 d e a b c (by simp [*])
    try rw [show ({d, e, a} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F305 : v {a, d, e} + w v b e + w v c d ≤ 1 + w v d e := by
    have h := H.c1 e d a b c (by simp [*])
    try rw [show ({e, d, a} : Finset (Fin 5)) = {a, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F306 : v {b, c, d} + w v a b + w v c e ≤ 1 + w v b c := by
    have h := H.c1 b c d a e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F307 : v {b, c, d} + w v a b + w v d e ≤ 1 + w v b d := by
    have h := H.c1 b d c a e (by simp [*])
    try rw [show ({b, d, c} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F309 : v {b, c, d} + w v a c + w v d e ≤ 1 + w v c d := by
    have h := H.c1 c d b a e (by simp [*])
    try rw [show ({c, d, b} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F312 : v {b, c, e} + w v a b + w v c d ≤ 1 + w v b c := by
    have h := H.c1 b c e a d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F313 : v {b, c, e} + w v a b + w v d e ≤ 1 + w v b e := by
    have h := H.c1 b e c a d (by simp [*])
    try rw [show ({b, e, c} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F318 : v {b, d, e} + w v a b + w v c d ≤ 1 + w v b d := by
    have h := H.c1 b d e a c (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F319 : v {b, d, e} + w v a b + w v c e ≤ 1 + w v b e := by
    have h := H.c1 b e d a c (by simp [*])
    try rw [show ({b, e, d} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F321 : v {b, d, e} + w v a d + w v c e ≤ 1 + w v d e := by
    have h := H.c1 d e b a c (by simp [*])
    try rw [show ({d, e, b} : Finset (Fin 5)) = {b, d, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have F323 : v {b, d, e} + w v a e + w v c d ≤ 1 + w v d e := by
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
    · linarith only [F27, F58, F194]
    · linarith only [F27, F54, F233]
    · linarith only [F10, F12, F27, F51, F95, sab, fa]
    · linarith only [F18, F20, F27, F54, F116, sab, fb]
    · linarith only [F65]
    · linarith only [F64, F245]
    · linarith only [F10, F12, F60, F95, sab, fa]
    · linarith only [F18, F20, F62, F116, sab, fb]
    · linarith only [F139, fa]
    · linarith only [F221, fa]
    · linarith only [F10, F12, F95, sab, fa]
    · linarith only [F116, F223]
    · linarith only [F163, fb]
    · linarith only [F233, fb]
    · linarith only [F101]
    · linarith only [F18, F20, F116, sab, fb]
  have LUd : Ld ≤ Ud := by
    rw [hLd, hUd]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · linarith only [F35, F59, F202]
    · linarith only [F197]
    · linarith only [F10, F12, F35, F52, F88, sab, fa]
    · linarith only [F18, F20, F35, F55, F109, sab, fb]
    · linarith only [F72]
    · linarith only [F71, F257]
    · linarith only [F10, F12, F67, F88, sab, fa]
    · linarith only [F18, F20, F69, F109, sab, fb]
    · linarith only [F147, fa]
    · linarith only [F219, fa]
    · linarith only [F10, F12, F88, sab, fa]
    · linarith only [F113, F263]
    · linarith only [F171, fb]
    · linarith only [F231, fb]
    · linarith only [F88, F213]
    · linarith only [F18, F20, F109, sab, fb]
  have LUe : Le ≤ Ue := by
    rw [hLe, hUe]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · linarith only [F43, F59, F203]
    · linarith only [F189]
    · linarith only [F10, F12, F43, F53, F81, sab, fa]
    · linarith only [F18, F20, F43, F56, F102, sab, fb]
    · linarith only [F76, F179]
    · linarith only [F78, F269]
    · linarith only [F10, F12, F74, F81, sab, fa]
    · linarith only [F18, F20, F76, F102, sab, fb]
    · linarith only [F155, fa]
    · linarith only [F217, fa]
    · linarith only [F10, F12, F81, sab, fa]
    · linarith only [F108]
    · linarith only [F179, fb]
    · linarith only [F229, fb]
    · linarith only [F85, F255]
    · linarith only [F18, F20, F102, sab, fb]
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
        · rw [e0, e1, e2]; linarith only [F27, F33, F35, F43, F49, F57, F137]
        · rw [e0, e1, e2]; linarith only [F27, F35, F57, F78, F269]
        · rw [e0, e1, e2]; linarith only [F27, F32, F217, fa]
        · rw [e0, e1, e2]; linarith only [F35, F40, F229, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F43, F48, F71, F257]
        · rw [e0, e1, e2]; linarith only [F18, F20, F27, F54, F69, F76]
        · rw [e0, e1, e2]; linarith only [F10, F12, F27, F51, F67, fa]
        · rw [e0, e1, e2]; linarith only [F18, F20, F27, F54, F69, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F27, F33, F219, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F27, F51, F74, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F15, fa]
        · rw [e0, e1, e2]; linarith only [F48, F263, sab]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F27, F33, F231, fb]
        · rw [e0, e1, e2]; linarith only [F18, F20, F27, F54, F76, fb]
        · rw [e0, e1, e2]; linarith only [F174, sab]
        · rw [e0, e1, e2]; linarith only [F18, F20, F27, F54, fb]
    ·
      rcases cd with e1 | e1 | e1 | e1
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F35, F41, F62, F233]
        · rw [e0, e1, e2]; linarith only [F18, F20, F35, F55, F62, F76]
        · rw [e0, e1, e2]; linarith only [F10, F12, F35, F52, F60, fa]
        · rw [e0, e1, e2]; linarith only [F18, F20, F35, F55, F62, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F18, F20, F25, F62, F69]
        · rw [e0, e1, e2]; linarith only [F18, F20, F62, F69, F76]
        · rw [e0, e1, e2]; linarith only [F10, F12, F60, F67, fa]
        · rw [e0, e1, e2]; linarith only [F18, F20, F62, F69, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F12, F43, F53, F60, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F60, F74, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F60, fa]
        · rw [e0, e1, e2]; linarith only [F270, sab]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F18, F20, F43, F56, F62, fb]
        · rw [e0, e1, e2]; linarith only [F18, F20, F62, F76, fb]
        · rw [e0, e1, e2]; linarith only [F272, sab]
        · rw [e0, e1, e2]; linarith only [F18, F20, F62, fb]
    ·
      rcases cd with e1 | e1 | e1 | e1
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F35, F43, F59, F221, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F35, F52, F74, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F35, F52, fa]
        · rw [e0, e1, e2]; linarith only [F49, F261, sab]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F12, F43, F53, F67, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F67, F74, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F67, fa]
        · rw [e0, e1, e2]; linarith only [F276, sab]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F12, F43, F53, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F74, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, fa]
        · rw [e0, e1, e2]; linarith only [F215, sab, fa]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F33, F241, sab]
        · rw [e0, e1, e2]; linarith only [F282, sab]
        · rw [e0, e1, e2]; linarith only [F213, sab, fa]
        · rw [e0, e1, e2]; linarith only [F223, sab, fb]
    ·
      rcases cd with e1 | e1 | e1 | e1
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F43, F49, F233, fb]
        · rw [e0, e1, e2]; linarith only [F18, F20, F35, F55, F76, fb]
        · rw [e0, e1, e2]; linarith only [F49, F265, sab]
        · rw [e0, e1, e2]; linarith only [F18, F20, F35, F55, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F18, F20, F43, F56, F69, fb]
        · rw [e0, e1, e2]; linarith only [F18, F20, F69, F76, fb]
        · rw [e0, e1, e2]; linarith only [F278, sab]
        · rw [e0, e1, e2]; linarith only [F18, F20, F69, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F33, F237, sab]
        · rw [e0, e1, e2]; linarith only [F284, sab]
        · rw [e0, e1, e2]; linarith only [F211, sab, fa]
        · rw [e0, e1, e2]; linarith only [F225, sab, fb]
      ·
        rcases ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F18, F20, F43, F56, fb]
        · rw [e0, e1, e2]; linarith only [F18, F20, F76, fb]
        · rw [e0, e1, e2]; linarith only [F227, sab, fb]
        · rw [e0, e1, e2]; linarith only [F18, F20, fb]
  have sU : 1 - w v a b ≤ Uc + Ud + Ue := by
    rcases Cc with e0 | e0 | e0 | e0
    ·
      rcases Cd with e1 | e1 | e1 | e1
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F136]
        · rw [e0, e1, e2]; linarith only [F58, F187, F194]
        · rw [e0, e1, e2]; linarith only [F83, F139, F187, sab, fa]
        · rw [e0, e1, e2]; linarith only [F105, F171, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F196]
        · rw [e0, e1, e2]; linarith only [F51, F139, F235]
        · rw [e0, e1, e2]; linarith only [F139, F288, sab, fa]
        · rw [e0, e1, e2]; linarith only [F163, F306, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F91, F155, sab, fa]
        · rw [e0, e1, e2]; linarith only [F91, F217, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F85, F88, F186, sab, fa]
        · rw [e0, e1, e2]; linarith only [F91, F106, F251, sab]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F112, F179, sab, fb]
        · rw [e0, e1, e2]; linarith only [F112, F229, sab, fb]
        · rw [e0, e1, e2]; linarith only [F81, F112, F215, sab]
        · rw [e0, e1, e2]; linarith only [F18, F20, F106, F109, F186, sab, fb]
    ·
      rcases Cd with e1 | e1 | e1 | e1
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F204]
        · rw [e0, e1, e2]; linarith only [F55, F58, F187, F202, F231, F247]
        · rw [e0, e1, e2]; linarith only [F147, F289, sab, fa]
        · rw [e0, e1, e2]; linarith only [F171, F307, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F56, F57, F195, F203, F229, F259]
        · rw [e0, e1, e2]; linarith only [F55, F231, F247]
        · rw [e0, e1, e2]; linarith only [F219, F289, sab, fa]
        · rw [e0, e1, e2]; linarith only [F231, F307, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F155, F295, sab, fa]
        · rw [e0, e1, e2]; linarith only [F217, F295, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F88, F289, sab, fa]
        · rw [e0, e1, e2]; linarith only [F26, F28, F90, F213, F227, F295, F306, F307, F309, sab, fa, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F179, F313, sab, fb]
        · rw [e0, e1, e2]; linarith only [F229, F313, sab, fb]
        · rw [e0, e1, e2]; linarith only [F111, F243, F288, F291, F313, sab]
        · rw [e0, e1, e2]; linarith only [F18, F20, F109, F307, sab, fb]
    ·
      rcases Cd with e1 | e1 | e1 | e1
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F99, F155, F202, sab, fa]
        · rw [e0, e1, e2]; linarith only [F98, F217, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F83, F95, F187, sab, fa]
        · rw [e0, e1, e2]; linarith only [F34, F36, F51, F97, F98, F106, F107, F211, F239, F302, sab]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F100, F219, sab, fa]
        · rw [e0, e1, e2]; linarith only [F219, F300, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F95, F288, sab, fa]
        · rw [e0, e1, e2]; linarith only [F303, F307, sab]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F10, F12, F90, F95, F195, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F95, F294, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F81, F88, F95, sab, fa]
        · rw [e0, e1, e2]; linarith only [F10, F12, F34, F36, F88, F97, F106, F294, F302, sab, fa]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F100, F113, F263, sab]
        · rw [e0, e1, e2]; linarith only [F305, F313, sab]
        · rw [e0, e1, e2]; linarith only [F10, F12, F42, F44, F81, F99, F111, F113, F243, F288, F289, F291, sab, fa]
        · rw [e0, e1, e2]; linarith only [F18, F20, F34, F36, F97, F106, F109, F113, F265, F300, F301, F305, sab, fb]
    ·
      rcases Cd with e1 | e1 | e1 | e1
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F121, F171, sab, fb]
        · rw [e0, e1, e2]; linarith only [F119, F229, sab, fb]
        · rw [e0, e1, e2]; linarith only [F87, F119, sab]
        · rw [e0, e1, e2]; linarith only [F18, F20, F104, F116, F187, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F121, F231, sab, fb]
        · rw [e0, e1, e2]; linarith only [F229, F319, sab, fb]
        · rw [e0, e1, e2]; linarith only [F85, F249, F288, F318, F321, sab]
        · rw [e0, e1, e2]; linarith only [F18, F20, F116, F306, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F42, F44, F52, F92, F93, F120, F121, F155, F249, F321, sab]
        · rw [e0, e1, e2]; linarith only [F92, F261, F294, F319, F323, sab]
        · rw [e0, e1, e2]; linarith only [F34, F36, F42, F44, F85, F92, F118, F120, F217, F219, sab, fa]
        · rw [e0, e1, e2]; linarith only [F18, F20, F42, F44, F92, F106, F120, F251, F306, F307, sab, fb]
      ·
        rcases Ce with e2 | e2 | e2 | e2
        · rw [e0, e1, e2]; linarith only [F18, F20, F111, F116, F195, sab, fb]
        · rw [e0, e1, e2]; linarith only [F18, F20, F116, F312, sab, fb]
        · rw [e0, e1, e2]; linarith only [F18, F20, F26, F28, F34, F36, F83, F85, F111, F116, F313, F318, F321, sab, fb]
        · rw [e0, e1, e2]; linarith only [F18, F20, F102, F109, F116, sab, fb]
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
  refine ⟨x, Or.inl xcore, {a, b}, ⟨a, by simp⟩, ?_, ?_⟩
  · rw [sum_pair ab, va, vb, sab]; rfl
  · intro i hi
    rcases mem_insert.1 hi with h | h
    · rw [h, va]; exact xa1
    · rw [mem_singleton.1 h, vb]; exact xb1


set_option maxHeartbeats 4000000 in
lemma E4 (H : Hyp v) (s : Fin 5 → Fin 5) {y : Fin 5 → ℝ} (yi : y ∈ imputations v)
    (hk : ∀ k, f v k ≤ y k) (hp : ∀ i j : Fin 5, i ≠ j → w v i j ≤ y i + y j)
    {a b c d e : Fin 5} (n : [a, b, c, d, e].Nodup)
    (hv : y a + y b + y c < v {a, b, c}) (big : 1 ≤ v {a, b, c} + m v d + m v e) :
    ∃ x ∈ W v s, Dominates v x y := by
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
  have fde := pp H de
  have yp : ∀ i, p v i ≤ y i := fun i => max_le (hk i) (y0 i)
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
  have fua : p v a ≤ ua := (yp a).trans ya.le
  have lama : v {a, b, c} + w v a d + w v a e - 1 ≤ 2 * ua := by
    linarith only [hla, (le_max_right (y a) la).trans la_]
  have umb : ub ≤ m v b := um_b
  have fub : p v b ≤ ub := (yp b).trans yb.le
  have lamb : v {a, b, c} + w v b d + w v b e - 1 ≤ 2 * ub := by
    linarith only [hlb, (le_max_right (y b) lb).trans lb_]
  have umc : uc ≤ m v c := um_c
  have fuc : p v c ≤ uc := (yp c).trans yc.le
  have lamc : v {a, b, c} + w v c d + w v c e - 1 ≤ 2 * uc := by
    linarith only [hlc, (le_max_right (y c) lc).trans lc_]
  have uwab : w v a b ≤ ua + ub := by linarith only [pab, ya, yb]
  have uwac : w v a c ≤ ua + uc := by linarith only [pac, ya, yc]
  have uwbc : w v b c ≤ ub + uc := by linarith only [pbc, yb, yc]
  have G10 : 3*f v a + 1 = w v a b + w v a c + w v a d + w v a e := by
    have h := f3 (v := v) (k := a) (a := b) (b := c) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G12 : f v a ≤ p v a := by
    have h := fp (v := v) a
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G18 : 3*f v b + 1 = w v a b + w v b c + w v b d + w v b e := by
    have h := f3 (v := v) (k := b) (a := a) (b := c) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G20 : f v b ≤ p v b := by
    have h := fp (v := v) b
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G26 : 3*f v c + 1 = w v a c + w v b c + w v c d + w v c e := by
    have h := f3 (v := v) (k := c) (a := a) (b := b) (c := d) (d := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G28 : f v c ≤ p v c := by
    have h := fp (v := v) c
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G59 : p v d + p v e ≤ w v d e := by
    have h := pp H (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G60 : v {a, b, c} ≤ w v a b + w v a c - p v a := by
    have h := H5' H (k := a) (a := b) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G62 : v {a, b, c} ≤ w v a b + w v b c - p v b := by
    have h := H5' H (k := b) (a := a) (b := c) (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G64 : v {a, b, c} ≤ w v a c + w v b c - p v c := by
    have h := H5' H (k := c) (a := a) (b := b) (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G67 : v {a, b, d} ≤ w v a b + w v a d - p v a := by
    have h := H5' H (k := a) (a := b) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G69 : v {a, b, d} ≤ w v a b + w v b d - p v b := by
    have h := H5' H (k := b) (a := a) (b := d) (by simp [*])
    try rw [show ({b, a, d} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G72 : v {a, b, d} ≤ m v d + w v a b := by
    have h := alpha H (a := d) (b := a) (c := b) (by simp [*])
    try rw [show ({d, a, b} : Finset (Fin 5)) = {a, b, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G74 : v {a, b, e} ≤ w v a b + w v a e - p v a := by
    have h := H5' H (k := a) (a := b) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G76 : v {a, b, e} ≤ w v a b + w v b e - p v b := by
    have h := H5' H (k := b) (a := a) (b := e) (by simp [*])
    try rw [show ({b, a, e} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G79 : v {a, b, e} ≤ m v e + w v a b := by
    have h := alpha H (a := e) (b := a) (c := b) (by simp [*])
    try rw [show ({e, a, b} : Finset (Fin 5)) = {a, b, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G81 : v {a, c, d} ≤ w v a c + w v a d - p v a := by
    have h := H5' H (k := a) (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G83 : v {a, c, d} ≤ w v a c + w v c d - p v c := by
    have h := H5' H (k := c) (a := a) (b := d) (by simp [*])
    try rw [show ({c, a, d} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G86 : v {a, c, d} ≤ m v d + w v a c := by
    have h := alpha H (a := d) (b := a) (c := c) (by simp [*])
    try rw [show ({d, a, c} : Finset (Fin 5)) = {a, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G88 : v {a, c, e} ≤ w v a c + w v a e - p v a := by
    have h := H5' H (k := a) (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G90 : v {a, c, e} ≤ w v a c + w v c e - p v c := by
    have h := H5' H (k := c) (a := a) (b := e) (by simp [*])
    try rw [show ({c, a, e} : Finset (Fin 5)) = {a, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G102 : v {b, c, d} ≤ w v b c + w v b d - p v b := by
    have h := H5' H (k := b) (a := c) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G104 : v {b, c, d} ≤ w v b c + w v c d - p v c := by
    have h := H5' H (k := c) (a := b) (b := d) (by simp [*])
    try rw [show ({c, b, d} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G106 : v {b, c, d} ≤ w v b d + w v c d - p v d := by
    have h := H5' H (k := d) (a := b) (b := c) (by simp [*])
    try rw [show ({d, b, c} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G107 : v {b, c, d} ≤ m v d + w v b c := by
    have h := alpha H (a := d) (b := b) (c := c) (by simp [*])
    try rw [show ({d, b, c} : Finset (Fin 5)) = {b, c, d} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G109 : v {b, c, e} ≤ w v b c + w v b e - p v b := by
    have h := H5' H (k := b) (a := c) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G111 : v {b, c, e} ≤ w v b c + w v c e - p v c := by
    have h := H5' H (k := c) (a := b) (b := e) (by simp [*])
    try rw [show ({c, b, e} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G114 : v {b, c, e} ≤ m v e + w v b c := by
    have h := alpha H (a := e) (b := b) (c := c) (by simp [*])
    try rw [show ({e, b, c} : Finset (Fin 5)) = {b, c, e} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G147 : w v a d ≤ m v d + p v a := by
    have h := h1 H (a := d) (b := a) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G155 : w v a e ≤ m v e + p v a := by
    have h := h1 H (a := e) (b := a) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G171 : w v b d ≤ m v d + p v b := by
    have h := h1 H (a := d) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G179 : w v b e ≤ m v e + p v b := by
    have h := h1 H (a := e) (b := b) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G187 : w v c d ≤ m v d + p v c := by
    have h := h1 H (a := d) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G195 : w v c e ≤ m v e + p v c := by
    have h := h1 H (a := e) (b := c) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G202 : w v d e ≤ m v d + p v e := by
    have h := h1 H (a := d) (b := e) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G203 : w v d e ≤ m v e + p v d := by
    have h := h1 H (a := e) (b := d) (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G215 : w v b e + w v a c + w v a d ≤ 1 + p v a := by
    have h := H.h3 a d c b e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G229 : w v c d + w v a b + w v b e ≤ 1 + p v b := by
    have h := H.h3 b e a c d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G231 : w v c e + w v a b + w v b d ≤ 1 + p v b := by
    have h := H.h3 b d a c e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G237 : w v a d + w v b c + w v c e ≤ 1 + p v c := by
    have h := H.h3 c e b a d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G241 : w v b d + w v a c + w v c e ≤ 1 + p v c := by
    have h := H.h3 c e a b d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G251 : w v a e + w v b d + w v c d ≤ 1 + p v d := by
    have h := H.h3 d c b a e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G270 : v {a, b, c} + w v a d + w v b e ≤ 1 + w v a b := by
    have h := H.c1 a b c d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G271 : v {a, b, c} + w v a d + w v c e ≤ 1 + w v a c := by
    have h := H.c1 a c b d e (by simp [*])
    try rw [show ({a, c, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G272 : v {a, b, c} + w v b d + w v a e ≤ 1 + w v a b := by
    have h := H.c1 b a c d e (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G273 : v {a, b, c} + w v b d + w v c e ≤ 1 + w v b c := by
    have h := H.c1 b c a d e (by simp [*])
    try rw [show ({b, c, a} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G274 : v {a, b, c} + w v c d + w v a e ≤ 1 + w v a c := by
    have h := H.c1 c a b d e (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G275 : v {a, b, c} + w v c d + w v b e ≤ 1 + w v b c := by
    have h := H.c1 c b a d e (by simp [*])
    try rw [show ({c, b, a} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G330 : v {a, b, c} + w v a d + 2*p v e ≤ 1 + w v a e := by
    have h := H.c2 a b c d e (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G331 : v {a, b, c} + w v b d + 2*p v e ≤ 1 + w v b e := by
    have h := H.c2 b a c d e (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G332 : v {a, b, c} + w v c d + 2*p v e ≤ 1 + w v c e := by
    have h := H.c2 c a b d e (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G333 : v {a, b, c} + w v a e + 2*p v d ≤ 1 + w v a d := by
    have h := H.c2 a b c e d (by simp [*])
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G334 : v {a, b, c} + w v b e + 2*p v d ≤ 1 + w v b d := by
    have h := H.c2 b a c e d (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  have G335 : v {a, b, c} + w v c e + 2*p v d ≤ 1 + w v c d := by
    have h := H.c2 c a b e d (by simp [*])
    try rw [show ({c, a, b} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    linarith only [h, sba, sca, sda, sea, scb, sdb, seb, sdc, sec, sed]
  obtain ⟨Ld, hLd⟩ : ∃ z : ℝ, z = max (p v d) (max (w v a d - ua) (max (w v b d - ub) (max (w v c d - uc) (max (v {a, b, d} - ua - ub) (max (v {a, c, d} - ua - uc) (v {b, c, d} - ub - uc)))))) := ⟨_, rfl⟩
  have Ldm : Ld ≤ m v d := by
    rw [hLd]
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (?_))))))
    · linarith only [G59, G202]
    · linarith only [G147, fua]
    · linarith only [G171, fub]
    · linarith only [G187, fuc]
    · linarith only [G72, uwab]
    · linarith only [G86, uwac]
    · linarith only [G107, uwbc]
  have cd : Ld = p v d ∨ Ld = w v a d - ua ∨ Ld = w v b d - ub ∨ Ld = w v c d - uc ∨ Ld = v {a, b, d} - ua - ub ∨ Ld = v {a, c, d} - ua - uc ∨ Ld = v {b, c, d} - ub - uc := by rw [hLd]; exact max7 _ _ _ _ _ _ _
  have gd : p v d ≤ Ld ∧ w v a d - ua ≤ Ld ∧ w v b d - ub ≤ Ld ∧ w v c d - uc ≤ Ld ∧ v {a, b, d} - ua - ub ≤ Ld ∧ v {a, c, d} - ua - uc ≤ Ld ∧ v {b, c, d} - ub - uc ≤ Ld := by rw [hLd]; exact le7 _ _ _ _ _ _ _
  obtain ⟨Le, hLe⟩ : ∃ z : ℝ, z = max (p v e) (max (w v a e - ua) (max (w v b e - ub) (max (w v c e - uc) (max (v {a, b, e} - ua - ub) (max (v {a, c, e} - ua - uc) (v {b, c, e} - ub - uc)))))) := ⟨_, rfl⟩
  have Lem : Le ≤ m v e := by
    rw [hLe]
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (?_))))))
    · linarith only [G59, G203]
    · linarith only [G155, fua]
    · linarith only [G179, fub]
    · linarith only [G195, fuc]
    · linarith only [G79, uwab]
    · linarith only [G90, G195, uwac]
    · linarith only [G114, uwbc]
  have ce : Le = p v e ∨ Le = w v a e - ua ∨ Le = w v b e - ub ∨ Le = w v c e - uc ∨ Le = v {a, b, e} - ua - ub ∨ Le = v {a, c, e} - ua - uc ∨ Le = v {b, c, e} - ub - uc := by rw [hLe]; exact max7 _ _ _ _ _ _ _
  have ge : p v e ≤ Le ∧ w v a e - ua ≤ Le ∧ w v b e - ub ≤ Le ∧ w v c e - uc ≤ Le ∧ v {a, b, e} - ua - ub ≤ Le ∧ v {a, c, e} - ua - uc ≤ Le ∧ v {b, c, e} - ub - uc ≤ Le := by rw [hLe]; exact le7 _ _ _ _ _ _ _
  have LL : Ld + Le ≤ 1 - v {a, b, c} := by
    rcases cd with e0 | e0 | e0 | e0 | e0 | e0 | e0
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G330, G333]
      · rw [e0, e1]; linarith only [G333, lama]
      · rw [e0, e1]; linarith only [G334, lamb]
      · rw [e0, e1]; linarith only [G335, lamc]
      · rw [e0, e1]; linarith only [G18, G20, G62, G76, G334, uwab]
      · rw [e0, e1]; linarith only [G26, G28, G64, G90, G335, uwac]
      · rw [e0, e1]; linarith only [G26, G28, G64, G111, G335, uwbc]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G330, lama]
      · rw [e0, e1]; linarith only [lama]
      · rw [e0, e1]; linarith only [G270, uwab]
      · rw [e0, e1]; linarith only [G271, uwac]
      · rw [e0, e1]; linarith only [G10, G12, G60, G74, uwab, lama]
      · rw [e0, e1]; linarith only [G10, G12, G60, G88, uwac, lama]
      · rw [e0, e1]; linarith only [G111, G237, us]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G331, lamb]
      · rw [e0, e1]; linarith only [G272, uwab]
      · rw [e0, e1]; linarith only [lamb]
      · rw [e0, e1]; linarith only [G273, uwbc]
      · rw [e0, e1]; linarith only [G18, G20, G62, G76, uwab, lamb]
      · rw [e0, e1]; linarith only [G90, G241, us]
      · rw [e0, e1]; linarith only [G18, G20, G62, G109, uwbc, lamb]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G332, lamc]
      · rw [e0, e1]; linarith only [G274, uwac]
      · rw [e0, e1]; linarith only [G275, uwbc]
      · rw [e0, e1]; linarith only [lamc]
      · rw [e0, e1]; linarith only [G76, G229, us]
      · rw [e0, e1]; linarith only [G26, G28, G64, G90, uwac, lamc]
      · rw [e0, e1]; linarith only [G26, G28, G64, G111, uwbc, lamc]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G18, G20, G62, G69, G331, uwab]
      · rw [e0, e1]; linarith only [G10, G12, G60, G67, uwab, lama]
      · rw [e0, e1]; linarith only [G18, G20, G62, G69, uwab, lamb]
      · rw [e0, e1]; linarith only [G69, G231, us]
      · rw [e0, e1]; linarith only [G10, G12, G60, G67, G74, uwab]
      · rw [e0, e1]; linarith only [G10, G12, G67, G88, uwab, uwac, lama, us]
      · rw [e0, e1]; linarith only [G18, G20, G69, G109, uwab, uwbc, lamb, us]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G26, G28, G64, G83, G332, uwac]
      · rw [e0, e1]; linarith only [G10, G12, G60, G81, uwac, lama]
      · rw [e0, e1]; linarith only [G81, G215, us]
      · rw [e0, e1]; linarith only [G26, G28, G64, G83, uwac, lamc]
      · rw [e0, e1]; linarith only [G10, G12, G74, G81, uwab, uwac, lama, us]
      · rw [e0, e1]; linarith only [G26, G28, G64, G83, G90, uwac]
      · rw [e0, e1]; linarith only [G26, G28, G83, G111, uwac, uwbc, lamc, us]
    ·
      rcases ce with e1 | e1 | e1 | e1 | e1 | e1 | e1
      · rw [e0, e1]; linarith only [G26, G28, G64, G104, G332, uwbc]
      · rw [e0, e1]; linarith only [G106, G251, us]
      · rw [e0, e1]; linarith only [G18, G20, G62, G102, uwbc, lamb]
      · rw [e0, e1]; linarith only [G26, G28, G64, G104, uwbc, lamc]
      · rw [e0, e1]; linarith only [G18, G20, G76, G102, uwab, uwbc, lamb, us]
      · rw [e0, e1]; linarith only [G26, G28, G90, G104, uwac, uwbc, lamc, us]
      · rw [e0, e1]; linarith only [G26, G28, G64, G104, G111, uwbc]
  have sha : v {a, b, c} + v {a, d, e} ≤ 1 + f v a := by
    have h := share H (k := a) (a := b) (b := c) (c := d) (d := e) (by simp [*])
    try rw [show ({a, b, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    exact h
  have shb : v {a, b, c} + v {b, d, e} ≤ 1 + f v b := by
    have h := share H (k := b) (a := a) (b := c) (c := d) (d := e) (by simp [*])
    try rw [show ({b, a, c} : Finset (Fin 5)) = {a, b, c} from by
      ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]] at h
    exact h
  have shc : v {a, b, c} + v {c, d, e} ≤ 1 + f v c := by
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
  have fd : (0 : ℝ) ≤ p v d := p0 d
  have fe : (0 : ℝ) ≤ p v e := p0 e
  have xcore : x ∈ core v := by
    refine mk_core5 H n x ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [va, vb, vc, vd, ve]
    all_goals linarith only [us, sde, tde, dl, dm, el, em, df, dwa, dwb, dwc, dab, dac, dbc, ef, ewa,
      ewb, ewc, eab, eac, ebc, sha, shb, shc, ya, yb, yc, um_a, um_b, um_c, fua, fub, fuc, fd, fe,
      uwab, uwac, uwbc, y0 a, y0 b, y0 c, fp (v := v) a, fp (v := v) b, fp (v := v) c]
  refine ⟨x, Or.inl xcore, {a, b, c}, ⟨a, by simp⟩, ?_, ?_⟩
  · rw [sum3 (by simp [*] : [a, b, c].Nodup), va, vb, vc]; exact us.le
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with h | h | h <;> rw [h]
    · rw [va]; exact ya
    · rw [vb]; exact yb
    · rw [vc]; exact yc


set_option maxHeartbeats 1000000 in
lemma E3 (H : Hyp v) (s : Fin 5 → Fin 5) {y : Fin 5 → ℝ} (yi : y ∈ imputations v)
    (hy : y ∉ W v s) (hk : ∀ k, f v k ≤ y k)
    (hp : ∀ a b : Fin 5, a ≠ b → w v a b ≤ y a + y b)
    (nobig : ∀ i j k d e : Fin 5, [i, j, k, d, e].Nodup → y i + y j + y k < v {i, j, k} →
      v {i, j, k} + m v d + m v e < 1) :
    ∃ x ∈ W v s, Dominates v x y := by
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := yi.2 i; rwa [H.zero] at this
  have ys : ∑ i, y i = 1 := by rw [yi.1, H.one]
  have yp : ∀ i, p v i ≤ y i := fun i => max_le (hk i) (y0 i)
  obtain ⟨r, hr⟩ : ∃ r, m v r < y r := by
    by_contra hc
    have le : ∀ r, y r ≤ m v r := fun r => not_lt.1 (fun h => hc ⟨r, h⟩)
    apply hy
    refine Or.inl (mk_core H ys y0 hp le (fun i j k n3 => ?_))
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
    have h1 := VNM.M5Q.h1 H (a := r) (b := i) (Ne.symm h)
    rw [ws (v := v) r i] at h1
    rw [xr]; linarith [yp i, gt i h]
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
  refine ⟨x, Or.inl xcore, univ.erase r, ⟨a, by simp [(Ne.symm ra)]⟩, ?_, ?_⟩
  · have := Finset.sum_erase_add univ x (mem_univ r)
    rw [xs, xr] at this
    have mr : v (univ.erase r) = 1 - m v r := by unfold m; ring
    linarith
  · intro i hi
    exact gt i (mem_erase.1 hi).1

/-! ### Theorem M5' -/

theorem stableM5' (H : Hyp v) (s : Fin 5 → Fin 5) (hs : ∀ k, s k ≠ k) : IsStable v (W v s) := by
  have sub : W v s ⊆ imputations v := by
    rintro x (hx | ⟨k, hf, hx⟩)
    · exact hx.1
    · exact seg_imp H (hs k).symm hf hx
  refine ⟨sub, fun y yi => ⟨fun hy => ?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, hd⟩
    exact internal H s (fun k _ => hs k) hx hy hd
  · by_contra hy
    apply h
    by_cases h1 : ∃ k, y k < f v k
    · obtain ⟨k, hk⟩ := h1
      exact E1 H s (fun k _ => hs k) yi hy hk
    have hk : ∀ k, f v k ≤ y k := fun k => not_lt.1 (fun h => h1 ⟨k, h⟩)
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

theorem solvableM5' (H : Hyp v) : Solvable v := by
  have h : ∀ k : Fin 5, k + 1 ≠ k := by decide
  exact ⟨_, stableM5' H (fun k => k + 1) h⟩

#print axioms stableM5'

end VNM.M5Q
