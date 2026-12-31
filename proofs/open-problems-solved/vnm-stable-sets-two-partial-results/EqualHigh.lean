import LargeNear

/-!
EXISTENCE-v41 section 20.1: the core alone, for `b > 1/3 + a`.

Six players, all pairs worth `a`, every triple worth exactly `b` or exactly `1 - b`,
`a < 1/8`, `1/3 + a < b ≤ 1/2`.  Every such game is solvable: the design is not used.
`d = 0` is paid `a`, `e = 1` gets nothing; every underpaid `z` is beaten by a point of the core of
the reduced four-player game, to which Theorem D applies.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.EqualHigh

open VNM.NearEqualAll VNM.Product VNM.TheoremT VNM.Joining

/-- The players other than `d = 0` and `e = 1`. -/
abbrev T : Finset (Fin 6) := {2, 3, 4, 5}

variable {v : Finset (Fin 6) → ℝ} {a b : ℝ}

/-- The hypotheses. -/
structure Hyp (v : Finset (Fin 6) → ℝ) (a b : ℝ) : Prop extends Near v a b 0 where
  a8 : a < 1 / 8
  b1 : 1 / 3 + a < b
  b2 : b ≤ 1 / 2

lemma Hyp.pair (h : Hyp v a b) (i j : Fin 6) (ij : i ≠ j) : v {i, j} = a := by
  have := abs_nonpos_iff.1 (h.pairs {i, j} (card_pair ij))
  linarith

lemma Hyp.triple (h : Hyp v a b) (S : Finset (Fin 6)) (k : S.card = 3) :
    v S = b ∨ v S = 1 - b := by
  rcases h.triples S k with t | t <;> have := abs_nonpos_iff.1 t
  · left; linarith
  · right; linarith

lemma Hyp.a0 (h : Hyp v a b) : 0 ≤ a := by
  have := h.sa {0} {1} (by decide)
  rw [h.zero, h.zero, add_zero] at this
  have p := h.pair 0 1 (by decide)
  rw [insert_eq] at p
  linarith

/-- `cap t = q - v (T - t)`. -/
def cap (v : Finset (Fin 6) → ℝ) (a : ℝ) (t : T) : ℝ := 1 - a - v (T.erase t.1)

lemma Hyp.cap_cases (h : Hyp v a b) (t : T) : cap v a t = b - a ∨ cap v a t = 1 - a - b := by
  have c : (T.erase t.1).card = 3 := by rw [card_erase_of_mem t.2]; rfl
  unfold cap
  rcases h.triple _ c with e | e <;> rw [e]
  · right; ring
  · left; ring

lemma Hyp.capl (h : Hyp v a b) (t : T) : b - a ≤ cap v a t := by
  have := h.b2
  rcases h.cap_cases t with e | e <;> rw [e]
  linarith

/-- A vector with sum `s` on a pair and `r` elsewhere, between bounds. -/
lemma two (l c : T → ℝ) (j k : Finset T) (dis : Disjoint j k) (cov : j ∪ k = univ)
    (lc : ∀ t, l t ≤ c t) (s r : ℝ) (s1 : ∑ t ∈ j, l t ≤ s) (s2 : s ≤ ∑ t ∈ j, c t)
    (r1 : ∑ t ∈ k, l t ≤ r) (r2 : r ≤ ∑ t ∈ k, c t) :
    ∃ x : T → ℝ, (∀ t, l t ≤ x t ∧ x t ≤ c t) ∧ ∑ t ∈ j, x t = s ∧ ∑ t ∈ k, x t = r ∧
      ∑ t, x t = s + r := by
  obtain ⟨x, xb, xs⟩ := VNM.Large.fill j l c (fun t _ => lc t) s s1 s2
  obtain ⟨y, yb, ys⟩ := VNM.Large.fill k l c (fun t _ => lc t) r r1 r2
  obtain ⟨u, hu⟩ : ∃ u : T → ℝ, ∀ t, u t = if t ∈ j then x t else y t := ⟨_, fun _ => rfl⟩
  have mk : ∀ t ∉ j, t ∈ k := fun t tj => by
    have : t ∈ j ∪ k := cov ▸ mem_univ t
    exact (mem_union.1 this).resolve_left tj
  have uj : ∑ t ∈ j, u t = s := by
    rw [← xs]; exact sum_congr rfl fun t tj => by rw [hu, if_pos tj]
  have uk : ∑ t ∈ k, u t = r := by
    rw [← ys]
    exact sum_congr rfl fun t tk => by
      rw [hu, if_neg fun tj => disjoint_left.1 dis tj tk]
  refine ⟨u, fun t => ?_, uj, uk, by rw [← cov, sum_union dis, uj, uk]⟩
  rw [hu]
  split_ifs with c
  exacts [xb t c, yb t (mk t c)]

lemma cardT : Fintype.card T = 4 := by decide

/-- The point of the core that beats `z`. -/
def Good (v : Finset (Fin 6) → ℝ) (a : ℝ) (z x : T → ℝ) : Prop :=
  (∑ t, x t = 1 - a) ∧ (∀ t, 0 ≤ x t ∧ x t ≤ cap v a t) ∧ (∀ s t, s ≠ t → a ≤ x s + x t) ∧
    B v T 0 a (pay v 0 1) z x

/-- A pair of `z` below `b - a`: domination on that pair. -/
lemma onPair (h : Hyp v a b) (z : T → ℝ) (z0 : ∀ t, 0 ≤ z t) (j l : T) (jl : j ≠ l)
    (small : z j + z l < b - a) : ∃ x, Good v a z x := by
  have a0 := h.a0
  have a8 := h.a8
  have b1 := h.b1
  have b2 := h.b2
  have zj := z0 j
  have zl := z0 l
  set K : Finset T := univ \ {j, l} with hK
  have cK : K.card = 2 := by
    rw [hK, card_sdiff_of_subset (subset_univ _), card_univ, cardT, card_pair jl]
  obtain ⟨i, k, ik, er⟩ := card_eq_two.1 cK
  have mi : i ∈ K := by rw [er]; simp
  have mk' : k ∈ K := by rw [er]; simp
  simp only [hK, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at mi mk'
  have cov : ({j, l} : Finset T) ∪ {i, k} = univ := by
    rw [← er, hK, union_sdiff_of_subset (subset_univ _)]
  have dis : Disjoint ({j, l} : Finset T) {i, k} := by rw [← er, hK]; exact disjoint_sdiff
  have cjl := h.capl j
  have cll := h.capl l
  have cil := h.capl i
  have ckl := h.capl k
  -- the two other capacities leave at most `b - a` for the pair
  have rest : 1 - a - (b - a) ≤ cap v a i + cap v a k := by
    rcases h.cap_cases i with e | e <;> rcases h.cap_cases k with f | f <;> rw [e, f] <;> linarith
  obtain ⟨δ, δ0, d1⟩ : ∃ δ : ℝ, 0 < δ ∧ z j + z l + 2 * δ ≤ b - a :=
    ⟨(b - a - (z j + z l)) / 2, by linarith, by linarith⟩
  obtain ⟨l0, hl⟩ : ∃ l0 : T → ℝ, ∀ t, l0 t = if t = j ∨ t = l then z t + δ else a :=
    ⟨_, fun _ => rfl⟩
  have lj : l0 j = z j + δ := by rw [hl, if_pos (Or.inl rfl)]
  have ll : l0 l = z l + δ := by rw [hl, if_pos (Or.inr rfl)]
  have li : l0 i = a := by rw [hl, if_neg (not_or.2 ⟨mi.1, mi.2⟩)]
  have lk : l0 k = a := by rw [hl, if_neg (not_or.2 ⟨mk'.1, mk'.2⟩)]
  have lc : ∀ t, l0 t ≤ cap v a t := fun t => by
    have := h.capl t
    rw [hl]
    split_ifs with c
    · rcases c with rfl | rfl <;> linarith
    · linarith
  set s := max (max (z j + z l + 2 * δ) a) (1 - a - cap v a i - cap v a k) with hs
  have s1 : z j + z l + 2 * δ ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have s2 : a ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have s3 : 1 - a - cap v a i - cap v a k ≤ s := le_max_right _ _
  have s4 : s ≤ b - a := max_le (max_le d1 (by linarith)) (by linarith)
  obtain ⟨x, xb, xj, xk, xs⟩ := two l0 (cap v a) {j, l} {i, k} dis cov lc s (1 - a - s)
    (by rw [sum_pair jl, lj, ll]; linarith) (by rw [sum_pair jl]; linarith)
    (by rw [sum_pair ik, li, lk]; linarith) (by rw [sum_pair ik]; linarith)
  rw [sum_pair jl] at xj
  rw [sum_pair ik] at xk
  have x0 : ∀ t, 0 ≤ x t := fun t => by
    refine le_trans ?_ (xb t).1
    rw [hl]
    split_ifs
    exacts [by linarith [z0 t], a0]
  have zx : z j < x j ∧ z l < x l := by
    have h1 := (xb j).1
    have h2 := (xb l).1
    rw [lj] at h1
    rw [ll] at h2
    constructor <;> linarith
  have xi : a ≤ x i := li ▸ (xb i).1
  have xk' : a ≤ x k := lk ▸ (xb k).1
  refine ⟨x, by rw [xs]; ring, fun t => ⟨x0 t, (xb t).2⟩, fun p q pq => ?_, ?_⟩
  · have mem : ∀ t : T, t = j ∨ t = l ∨ t = i ∨ t = k := fun t => by
      have : t ∈ ({j, l} : Finset T) ∪ {i, k} := cov ▸ mem_univ t
      simpa only [mem_union, mem_insert, mem_singleton, or_assoc] using this
    have x0j := x0 j
    have x0l := x0 l
    have x0i := x0 i
    have x0k := x0 k
    rcases mem p with e | e | e | e <;> rcases mem q with f | f | f | f <;> rw [e, f] <;>
      first
        | exact absurd (e.trans f.symm) pq
        | linarith
  · refine ⟨{j, l}, insert_nonempty _ _, fun hP => ?_, fun t ht => ?_, ?_⟩
    · have := congrArg card hP
      rw [card_pair jl, card_univ, cardT] at this
      exact absurd this (by decide)
    · rcases mem_insert.1 ht with e | ht
      · rw [e]; exact zx.1
      · rw [mem_singleton.1 ht]; exact zx.2
    · rw [sum_pair jl, xj]
      refine le_max_of_le_right ?_
      rw [map_insert, map_singleton]
      have c : ({0, j.1, l.1} : Finset (Fin 6)).card = 3 := by
        have h0 : ∀ t : T, (0 : Fin 6) ≠ t.1 := by decide
        rw [card_insert_of_notMem (by simp [h0 j, h0 l]),
          card_pair fun c => jl (Subtype.ext c)]
      show s ≤ v {0, j.1, l.1} - a
      rcases h.triple _ c with e | e <;> rw [e] <;> linarith

/-- All pairs of `z` at least `b - a`: domination on a triple. -/
lemma onTriple (h : Hyp v a b) (z : T → ℝ) (z0 : ∀ t, 0 ≤ z t) (zs : ∑ t, z t ≤ 1)
    (big : ∀ j l : T, j ≠ l → b - a ≤ z j + z l) : ∃ x, Good v a z x := by
  have a0 := h.a0
  have a8 := h.a8
  have b1 := h.b1
  have b2 := h.b2
  have ne : Nonempty T := Fintype.card_pos_iff.1 (by rw [cardT]; decide)
  -- at most one capacity is reached
  have one : ∀ i k : T, i ≠ k → cap v a i ≤ z i → cap v a k ≤ z k → False := by
    intro i k ik hi hk
    have c : (univ \ {i, k} : Finset T).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, cardT, card_pair ik]
    obtain ⟨j, l, jl, er⟩ := card_eq_two.1 c
    have split : ∑ t, z t = z i + z k + (z j + z l) := by
      rw [← sum_sdiff (subset_univ {i, k}), er, sum_pair jl, sum_pair ik]; ring
    have := big j l jl
    have ci := h.capl i
    have ck := h.capl k
    linarith
  obtain ⟨t, rest, tl⟩ : ∃ t : T, (∀ j, j ≠ t → z j < cap v a j) ∧
      (cap v a t ≤ z t ∨ ∀ j, z j ≤ z t) := by
    by_cases c : ∃ t, cap v a t ≤ z t
    · obtain ⟨t, ht⟩ := c
      refine ⟨t, fun j jt => ?_, Or.inl ht⟩
      exact not_le.1 fun cj => one j t jt cj ht
    · rw [not_exists] at c
      obtain ⟨t, -, ht⟩ := exists_max_image univ z univ_nonempty
      exact ⟨t, fun j _ => not_le.1 (c j), Or.inr fun j => ht j (mem_univ _)⟩
  have c3 : ((univ : Finset T).erase t).card = 3 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, cardT]
  obtain ⟨i, j, k, ij, ik, jk, er⟩ := card_eq_three.1 c3
  have sum3 : ∀ f : T → ℝ, ∑ s, f s = f i + f j + f k + f t := fun f => by
    rw [← sum_erase_add univ f (mem_univ t), er, sum_insert (by simp [ij, ik]), sum_pair jk]
    ring
  have ti : i ≠ t := (mem_erase.1 (er ▸ (by simp : i ∈ ({i, j, k} : Finset T)))).1
  have tj : j ≠ t := (mem_erase.1 (er ▸ (by simp : j ∈ ({i, j, k} : Finset T)))).1
  have tk : k ≠ t := (mem_erase.1 (er ▸ (by simp : k ∈ ({i, j, k} : Finset T)))).1
  have zs' := zs
  rw [sum3] at zs'
  have zi := z0 i
  have zj := z0 j
  have zk := z0 k
  have others : z i + z j + z k < 1 - 2 * a := by
    rcases tl with tl | tl
    · have := h.capl t
      linarith
    · have := tl i
      have := tl j
      have := tl k
      by_cases c : z t ≤ 2 * a
      · linarith
      · linarith
  have gi : 0 < cap v a i - z i := by linarith [rest i ti]
  have gj : 0 < cap v a j - z j := by linarith [rest j tj]
  have gk : 0 < cap v a k - z k := by linarith [rest k tk]
  obtain ⟨δ, δ0, fit, di, dj, dk⟩ : ∃ δ : ℝ, 0 < δ ∧ z i + z j + z k + 3 * δ ≤ 1 - 2 * a ∧
      z i + δ ≤ cap v a i ∧ z j + δ ≤ cap v a j ∧ z k + δ ≤ cap v a k := by
    refine ⟨min ((1 - 2 * a - (z i + z j + z k)) / 3)
      (min (cap v a i - z i) (min (cap v a j - z j) (cap v a k - z k))), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min gi (lt_min gj gk))
    · have := min_le_left ((1 - 2 * a - (z i + z j + z k)) / 3)
        (min (cap v a i - z i) (min (cap v a j - z j) (cap v a k - z k)))
      linarith
    · have := (min_le_right ((1 - 2 * a - (z i + z j + z k)) / 3) _).trans
        (min_le_left (cap v a i - z i) (min (cap v a j - z j) (cap v a k - z k)))
      linarith
    · have := (min_le_right ((1 - 2 * a - (z i + z j + z k)) / 3) _).trans
        ((min_le_right (cap v a i - z i) _).trans
          (min_le_left (cap v a j - z j) (cap v a k - z k)))
      linarith
    · have := (min_le_right ((1 - 2 * a - (z i + z j + z k)) / 3) _).trans
        ((min_le_right (cap v a i - z i) _).trans
          (min_le_right (cap v a j - z j) (cap v a k - z k)))
      linarith
  obtain ⟨l0, hl⟩ : ∃ l0 : T → ℝ, ∀ s, l0 s = if s = t then a else z s + δ := ⟨_, fun _ => rfl⟩
  have li : l0 i = z i + δ := by rw [hl, if_neg ti]
  have lj : l0 j = z j + δ := by rw [hl, if_neg tj]
  have lk : l0 k = z k + δ := by rw [hl, if_neg tk]
  have lt : l0 t = a := by rw [hl, if_pos rfl]
  have memr : ∀ s : T, s ≠ t → s = i ∨ s = j ∨ s = k := fun s st => by
    have : s ∈ (univ : Finset T).erase t := mem_erase.2 ⟨st, mem_univ _⟩
    rwa [er, mem_insert, mem_insert, mem_singleton] at this
  have lc : ∀ s ∈ (univ : Finset T), l0 s ≤ cap v a s := fun s _ => by
    by_cases st : s = t
    · rw [st, lt]; linarith [h.capl t]
    rcases memr s st with e | e | e <;> rw [e]
    · rw [li]; exact di
    · rw [lj]; exact dj
    · rw [lk]; exact dk
  have capsum : 1 - a ≤ ∑ s, cap v a s := by
    have low : ∀ s : T, b - a ≤ cap v a s := h.capl
    have : ∑ _s : T, (b - a) ≤ ∑ s, cap v a s := sum_le_sum fun s _ => low s
    rw [sum_const, card_univ, cardT, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have la : ∑ s, l0 s ≤ 1 - a := by rw [sum3, li, lj, lk, lt]; linarith
  obtain ⟨x, xb, xs⟩ := VNM.Large.fill univ l0 (cap v a) lc _ la capsum
  have zx : ∀ s, s ≠ t → z s < x s := fun s st => by
    have := (xb s (mem_univ _)).1
    rw [hl, if_neg st] at this
    linarith
  have xt : a ≤ x t := lt ▸ (xb t (mem_univ _)).1
  have x0 : ∀ s, 0 ≤ x s := fun s => by
    by_cases st : s = t
    · rw [st]; linarith
    · linarith [zx s st, z0 s]
  refine ⟨x, xs, fun s => ⟨x0 s, (xb s (mem_univ _)).2⟩, fun p q pq => ?_, ?_⟩
  · by_cases pt : p = t
    · rw [pt]; linarith [x0 q]
    by_cases qt : q = t
    · rw [qt]; linarith [x0 p]
    have := big p q pq
    linarith [zx p pt, zx q qt]
  · refine ⟨univ.erase t, card_pos.1 (by omega), fun hP => ?_,
      fun s hs => zx s (mem_erase.1 hs).1, ?_⟩
    · have := congrArg card hP
      rw [c3, card_univ, cardT] at this
      exact absurd this (by decide)
    · refine le_max_of_le_right ?_
      rw [VNM.Large.erase_map]
      have comp : (insert 0 (T.erase t.1))ᶜ = ({1, t.1} : Finset (Fin 6)) := by
        have : ∀ t ∈ T, (insert 0 (T.erase t))ᶜ = ({1, t} : Finset (Fin 6)) := by decide
        exact this t.1 t.2
      have s := h.cs (insert 0 (T.erase t.1))
      have h1 : ∀ t : T, (1 : Fin 6) ≠ t.1 := by decide
      rw [comp, h.one, h.pair 1 t.1 (h1 t)] at s
      have sp := sum_erase_add univ x (mem_univ t)
      linarith

/-- **Section 20.1**: every equal-pairs game with `b > 1/3 + a` is solvable. -/
theorem solvable (h : Hyp v a b) : Solvable v := by
  have a0 := h.a0
  have a8 := h.a8
  have b1 := h.b1
  have b2 := h.b2
  have p01 : v {0, 1} = a := h.pair 0 1 (by decide)
  have pos : ∀ S : Finset (Fin 6), 0 ≤ v S := by
    intro S
    have empty : v ∅ = 0 := by
      have := h.cs ∅
      rw [compl_empty] at this
      linarith
    induction S using Finset.induction with
    | empty => exact empty.ge
    | insert i S hi ih =>
      have := h.sa {i} S (by simpa using hi)
      rw [h.zero, ← insert_eq] at this
      linarith
  have qv : q v T (pay v 0 1) = 1 - a := by
    unfold q pay
    rw [h.one, show (T : Finset (Fin 6))ᶜ = {0, 1} by decide, sum_pair (by decide), if_pos rfl,
      if_neg (by decide), add_zero, p01]
  have subU : sub v T (pay v 0 1) univ = 1 - a := by
    unfold sub; rw [if_pos rfl, qv]
  have subP : ∀ P : Finset T, P ≠ univ → sub v T (pay v 0 1) P =
      v (P.map (Function.Embedding.subtype _)) := fun P hP => by
    unfold sub restrict; rw [if_neg hP]
  have nu : ∀ P : Finset T, P.card < 4 → P ≠ univ := fun P hP c => by
    rw [c, card_univ, cardT] at hP; omega
  have img1 : ∀ i : T, sub v T (pay v 0 1) {i} = 0 := fun i => by
    rw [subP _ (nu _ (by simp)), map_singleton]
    exact h.zero _
  have img2 : ∀ i j : T, i ≠ j → sub v T (pay v 0 1) {i, j} = a := fun i j ij => by
    rw [subP _ (nu _ (card_le_two.trans_lt (by decide))), map_insert, map_singleton]
    exact h.pair _ _ fun c => ij (Subtype.ext c)
  have img3 : ∀ r : T, sub v T (pay v 0 1) (univ.erase r) = v (T.erase r.1) := fun r => by
    rw [subP _ (nu _ (by rw [card_erase_of_mem (mem_univ _), card_univ, cardT]; decide)),
      VNM.Large.erase_map]
  have mm : ∀ i : T, VNM.FourD.m (sub v T (pay v 0 1)) i = cap v a i := fun i => by
    unfold VNM.FourD.m cap
    rw [subU, img3]
  have D : VNM.FourD.Hyp (sub v T (pay v 0 1)) := by
    refine ⟨img1, fun i j ij => ?_, fun i j r ij ri rj => ?_, fun i j ij => ?_⟩
    · rw [img2 i j ij]; exact a0
    · rw [img2 i j ij, img3]
      have s : ({i.1, j.1} : Finset (Fin 6)) ⊆ T.erase r.1 := by
        intro t ht
        rcases mem_insert.1 ht with e | ht
        · rw [e]; exact mem_erase.2 ⟨fun c => ri (Subtype.ext c.symm), i.2⟩
        · rw [mem_singleton.1 ht]; exact mem_erase.2 ⟨fun c => rj (Subtype.ext c.symm), j.2⟩
      have := h.sa {i.1, j.1} (T.erase r.1 \ {i.1, j.1}) disjoint_sdiff
      rw [union_sdiff_of_subset s, h.pair _ _ fun c => ij (Subtype.ext c)] at this
      linarith [pos (T.erase r.1 \ {i.1, j.1})]
    · rw [img2 i j ij, mm]
      linarith [h.capl i]
  have red : Solvable (sub v T (pay v 0 1)) := four_solvable _ cardT (Or.inl D)
  have trap : Trap v T 0 1 := by
    intro z z0 zs
    rw [h.one] at zs
    obtain ⟨x, xs, xb, xp, Bx⟩ : ∃ x, Good v a z x := by
      by_cases c : ∃ j l : T, j ≠ l ∧ z j + z l < b - a
      · obtain ⟨j, l, jl, small⟩ := c
        exact onPair h z z0 j l jl small
      · refine onTriple h z z0 zs.le fun j l jl => ?_
        exact not_lt.1 fun s => c ⟨j, l, jl, s⟩
    rw [← p01] at Bx
    have xc : ∀ P : Finset T, sub v T (pay v 0 1) P ≤ ∑ i ∈ P, x i := by
      intro P
      have le4 : P.card ≤ 4 := by rw [← cardT]; exact card_le_univ P
      obtain ⟨n, hn⟩ : ∃ n, P.card = n := ⟨_, rfl⟩
      have n4 : n ≤ 4 := hn ▸ le4
      interval_cases n
      · rw [card_eq_zero.1 hn, sum_empty, subP _ (nu _ (by simp)), map_empty]
        have := h.cs ∅
        rw [compl_empty] at this
        linarith
      · obtain ⟨i, e⟩ := card_eq_one.1 hn
        rw [e, sum_singleton, img1]
        exact (xb i).1
      · obtain ⟨i, j, ij, e⟩ := card_eq_two.1 hn
        rw [e, sum_pair ij, img2 i j ij]
        exact xp i j ij
      · have c1 : Pᶜ.card = 1 := by rw [card_compl, cardT, hn]
        obtain ⟨r, er⟩ := card_eq_one.1 c1
        have e : P = univ.erase r := by rw [← compl_compl P, er, ← compl_singleton]
        have sp := sum_erase_add univ x (mem_univ r)
        have := (xb r).2
        unfold cap at this
        rw [e, img3]
        linarith
      · have e : P = univ := eq_univ_of_card _ (by rw [hn, cardT])
        rw [e, subU, xs]
    have xI : x ∈ imputations (sub v T (pay v 0 1)) := by
      refine ⟨by rw [subU, xs], fun i => ?_⟩
      rw [img1]; exact (xb i).1
    refine ⟨x, xI, Bx, fun x' _ dom => ?_⟩
    obtain ⟨S, ne, le, lt⟩ := dom
    have := sum_lt_sum_of_nonempty ne lt
    linarith [xc S]
  exact joined v T 0 1 h.zero h.sa h.cs (by decide) (by decide) (by decide) trap red

/-! ## A member -/

/-- The type 13 game with `a = 1/20`, `b = 9/20`. -/
theorem design_solvable : Solvable VNM.LargeNear.design :=
  solvable ⟨VNM.LargeNear.design_setting.toNear, by norm_num, by norm_num, by norm_num⟩

end VNM.EqualHigh

#print axioms VNM.EqualHigh.solvable
#print axioms VNM.EqualHigh.design_solvable
