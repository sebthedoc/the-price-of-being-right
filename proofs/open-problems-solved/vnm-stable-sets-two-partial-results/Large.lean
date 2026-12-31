import Joining

/-!
# EXISTENCE-v41, section 18.1: core-alone at larger `b`

Six players (any `N` with a four-element `T`), `v univ = 1`, `d` is paid `p = v {d,e}`, `e` gets
nothing, `w` is `v` on `T` at total `q = 1 - p`, `cap t = q - v (T - t)`.  Every underpaid `z` is
beaten by a point of the core of `w`, so `{x_d = p, x_e = 0} × V` is stable for a stable set `V`
of `w`, which Theorem D provides.

`h` is a real number with `h ≤ cap t` for **all** `t` and `h ≤ b + ε - p`.  When `U` is not empty
this holds for `h = min over U of cap t`, the text's `h` (`solvable_of_U`).  When `U` is empty the
text gives no bound for `h`; here it still has to satisfy these two inequalities.
-/

open Finset

namespace VNM.Large

open VNM.Product VNM.TheoremT VNM.Joining

/-- A vector between two bounds with a prescribed sum on `s`. -/
lemma fill {ι : Type*} (s : Finset ι) (l c : ι → ℝ) (lc : ∀ i ∈ s, l i ≤ c i) (a : ℝ)
    (la : ∑ i ∈ s, l i ≤ a) (ac : a ≤ ∑ i ∈ s, c i) :
    ∃ x : ι → ℝ, (∀ i ∈ s, l i ≤ x i ∧ x i ≤ c i) ∧ ∑ i ∈ s, x i = a := by
  obtain ⟨θ, θ0, θ1, e⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      θ * (∑ i ∈ s, c i - ∑ i ∈ s, l i) = a - ∑ i ∈ s, l i := by
    by_cases h : ∑ i ∈ s, c i - ∑ i ∈ s, l i = 0
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have pos : 0 < ∑ i ∈ s, c i - ∑ i ∈ s, l i := lt_of_le_of_ne (by linarith) (Ne.symm h)
      refine ⟨(a - ∑ i ∈ s, l i) / (∑ i ∈ s, c i - ∑ i ∈ s, l i),
        div_nonneg (by linarith) pos.le, (div_le_one pos).2 (by linarith), div_mul_cancel₀ _ h⟩
  refine ⟨fun i => l i + θ * (c i - l i), fun i hi => ?_, ?_⟩
  · have d : 0 ≤ c i - l i := by linarith [lc i hi]
    have h1 := mul_nonneg θ0 d
    have h2 := mul_le_mul_of_nonneg_right θ1 d
    constructor <;> linarith
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    linarith

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N) (d e : N)

/-- The capacity of `t`. -/
def cap (t : T) : ℝ := 1 - v {d, e} - v (T.erase t.1)

structure Hyp (U : Finset T) (b ε α β h : ℝ) : Prop where
  zero : ∀ i, v {i} = 0
  sa : Superadditive v
  cs : ConstantSum v
  one : v univ = 1
  de : d ≠ e
  hTc : Tᶜ = {d, e}
  four : T.card = 4
  ε0 : 0 ≤ ε
  bε : b + ε ≤ 1 / 2
  β0 : 0 ≤ β
  α0 : 0 ≤ α
  pairs : ∀ s t : T, s ≠ t → v {s.1, t.1} ≤ 2 * β
  capA : ∀ t : T, 2 * β ≤ cap v T d e t
  eT : ∀ t : T, v {e, t.1} ≤ α
  strong : ∀ t ∈ U, v (T.erase t.1) ≤ 1 - b + ε
  weak : ∀ t ∉ U, v (T.erase t.1) ≤ b + ε
  dpairs : ∀ j l : T, j ≠ l → b - ε ≤ v {d, j.1, l.1}
  U2 : U.card ≤ 2
  hcap : ∀ t : T, h ≤ cap v T d e t
  hη : h ≤ b + ε - v {d, e}
  c1 : v {d, e} + max α β < 1 / 4
  c2 : v {d, e} + max α β + β < 1 / 3
  c3 : v {d, e} + 2 * β + max α β < h
  c4 : 2 * v {d, e} + β + 6 * ε < h
  SW : U.card = 2 → ((∀ j l : T, j ∉ U → l ∉ U → j ≠ l → 1 - b - ε ≤ v {d, j.1, l.1}) ∧
      3 * v {d, e} + β + 3 * ε < b) ∨ (1 + β + 2 * ε) / 3 < h

variable {v T d e} {U : Finset T} {b ε α β h : ℝ}

/-- What an underpaid `z` needs: a point of the core of `w` that beats it. -/
def Good (v : Finset N → ℝ) (T : Finset N) (d e : N) (β : ℝ) (z x : T → ℝ) : Prop :=
  (∑ i, x i = 1 - v {d, e}) ∧ (∀ i, β ≤ x i ∧ x i ≤ cap v T d e i) ∧
    B v T d (v {d, e}) (pay v d e) z x

namespace Hyp

variable (H : Hyp v T d e U b ε α β h)
include H

lemma p0 : 0 ≤ v {d, e} := by
  have := H.sa {d} {e} (by simpa using H.de)
  rwa [H.zero, H.zero, add_zero, ← insert_eq] at this

lemma cardT : Fintype.card T = 4 := by rw [Fintype.card_coe]; exact H.four

/-- The worth of the pair `d` + ... on `{j,l}`. -/
lemma img (j l : T) : (({j, l} : Finset T).map (Function.Embedding.subtype _)) = {j.1, l.1} := by
  rw [map_insert, map_singleton]; rfl

end Hyp

lemma erase_map (t : T) :
    ((univ : Finset T).erase t).map (Function.Embedding.subtype _) = T.erase t.1 := by
  rw [map_erase, univ_eq_attach, attach_map_val]
  rfl

/-- Domination on two players. -/
lemma B2 (H : Hyp v T d e U b ε α β h) {z x : T → ℝ} (j l : T) (jl : j ≠ l) (a : z j < x j)
    (c : z l < x l) (le : x j + x l ≤ v {d, j.1, l.1} - v {d, e}) :
    B v T d (v {d, e}) (pay v d e) z x := by
  refine ⟨{j, l}, insert_nonempty _ _, fun hP => ?_, fun i hi => ?_, ?_⟩
  · have := congrArg card hP
    rw [card_pair jl, card_univ, H.cardT] at this
    exact absurd this (by decide)
  · rcases mem_insert.1 hi with e' | hi
    · rw [e']; exact a
    · rw [mem_singleton.1 hi]; exact c
  · rw [sum_pair jl]
    refine le_max_of_le_right ?_
    rw [H.img]
    exact le

/-- Domination on three players. -/
lemma B3 (H : Hyp v T d e U b ε α β h) {z x : T → ℝ} (t : T) (a : ∀ i, i ≠ t → z i < x i)
    (sx : ∑ i, x i = 1 - v {d, e}) (le : α ≤ x t) :
    B v T d (v {d, e}) (pay v d e) z x := by
  have c3 : ((univ : Finset T).erase t).card = 3 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, H.cardT]
  refine ⟨univ.erase t, card_pos.1 (by omega), fun hP => ?_,
    fun i hi => a i (mem_erase.1 hi).1, ?_⟩
  · have := congrArg card hP
    rw [c3, card_univ, H.cardT] at this
    exact absurd this (by decide)
  · refine le_max_of_le_right ?_
    rw [erase_map]
    have te : t.1 ≠ e := fun c => by
      have : t.1 ∈ Tᶜ := by rw [H.hTc, c]; simp
      exact mem_compl.1 this t.2
    have td : t.1 ≠ d := fun c => by
      have : t.1 ∈ Tᶜ := by rw [H.hTc, c]; simp
      exact mem_compl.1 this t.2
    have dT : d ∉ T := mem_compl.1 (by rw [H.hTc]; simp)
    have comp : (insert d (T.erase t.1))ᶜ = {e, t.1} := by
      ext i
      have m : i ∉ T ↔ i = d ∨ i = e := by
        rw [← mem_compl, H.hTc, mem_insert, mem_singleton]
      rw [mem_compl, mem_insert, mem_erase, mem_insert, mem_singleton]
      constructor
      · intro hi
        rw [not_or] at hi
        by_cases c : i = t.1
        · exact Or.inr c
        · by_cases iT : i ∈ T
          · exact absurd ⟨c, iT⟩ hi.2
          · rcases m.1 iT with x1 | x1
            · exact absurd x1 hi.1
            · exact Or.inl x1
      · rintro (x1 | x1) (x2 | ⟨x2, x3⟩)
        · exact H.de (x2.symm.trans x1)
        · exact m.2 (Or.inr x1) x3
        · exact td (x1.symm.trans x2)
        · exact x2 x1
    have s := H.cs (insert d (T.erase t.1))
    rw [comp, H.one] at s
    have et := H.eT t
    have sp := sum_erase_add univ x (mem_univ t)
    linarith

/-- Few large coordinates: domination on a triple. -/
lemma small (H : Hyp v T d e U b ε α β h) (z : T → ℝ) (z0 : ∀ i, 0 ≤ z i) (zs : ∑ i, z i ≤ 1)
    (E : (univ.filter fun i => cap v T d e i ≤ z i).card ≤ 1) : ∃ x, Good v T d e β z x := by
  have p0 := H.p0
  have four := H.cardT
  set m := max α β with hm
  have mα : α ≤ m := le_max_left _ _
  have mβ : β ≤ m := le_max_right _ _
  have c1 := H.c1
  have c2 := H.c2
  have c3 := H.c3
  rw [← hm] at c1 c2 c3
  have β0 := H.β0
  have capm : ∀ t : T, m ≤ cap v T d e t := fun t => by
    linarith [H.hcap t]
  have capβ : ∀ t : T, β ≤ cap v T d e t := fun t => by linarith [H.capA t]
  have ne : Nonempty T := Fintype.card_pos_iff.1 (by rw [four]; decide)
  -- the special player
  obtain ⟨t, rest, tl⟩ : ∃ t : T, (∀ j, j ≠ t → z j < cap v T d e j) ∧
      (cap v T d e t ≤ z t ∨ ∀ j, z j ≤ z t) := by
    by_cases c : ∃ t, cap v T d e t ≤ z t
    · obtain ⟨t, ht⟩ := c
      refine ⟨t, fun j jt => ?_, Or.inl ht⟩
      by_contra cj
      rw [not_lt] at cj
      exact jt (card_le_one.1 E j (mem_filter.2 ⟨mem_univ _, cj⟩) t
        (mem_filter.2 ⟨mem_univ _, ht⟩))
    · rw [not_exists] at c
      obtain ⟨t, -, ht⟩ := exists_max_image univ z univ_nonempty
      exact ⟨t, fun j _ => not_le.1 (c j), Or.inr fun j => ht j (mem_univ _)⟩
  have c3' : ((univ : Finset T).erase t).card = 3 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, four]
  obtain ⟨i, j, k, ij, ik, jk, er⟩ := card_eq_three.1 c3'
  have sum3 : ∀ f : T → ℝ, ∑ s, f s = f i + f j + f k + f t := fun f => by
    rw [← sum_erase_add univ f (mem_univ t), er,
      sum_insert (by simp [ij, ik]), sum_pair jk]
    ring
  have memr : ∀ s : T, s ≠ t → s = i ∨ s = j ∨ s = k := fun s st => by
    have : s ∈ (univ : Finset T).erase t := mem_erase.2 ⟨st, mem_univ _⟩
    rwa [er, mem_insert, mem_insert, mem_singleton] at this
  have ti : i ≠ t := (mem_erase.1 (er ▸ (by simp : i ∈ ({i, j, k} : Finset T)))).1
  have tj : j ≠ t := (mem_erase.1 (er ▸ (by simp : j ∈ ({i, j, k} : Finset T)))).1
  have tk : k ≠ t := (mem_erase.1 (er ▸ (by simp : k ∈ ({i, j, k} : Finset T)))).1
  have zs' := zs
  rw [sum3] at zs'
  have zi := z0 i
  have zj := z0 j
  have zk := z0 k
  have zt := z0 t
  -- the slack of the start
  obtain ⟨δ, δ0, fit, di, dj, dk⟩ : ∃ δ : ℝ, 0 < δ ∧
      max (z i + δ) β + max (z j + δ) β + max (z k + δ) β + m ≤ 1 - v {d, e} ∧
      z i + δ ≤ cap v T d e i ∧ z j + δ ≤ cap v T d e j ∧ z k + δ ≤ cap v T d e k := by
    have gi : 0 < cap v T d e i - z i := by linarith [rest i ti]
    have gj : 0 < cap v T d e j - z j := by linarith [rest j tj]
    have gk : 0 < cap v T d e k - z k := by linarith [rest k tk]
    obtain ⟨s, s0, f1, f2, f3, f4, f5⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 4 - v {d, e} - m ∧
        s ≤ 1 / 3 - v {d, e} - m - β ∧ s ≤ h - v {d, e} - 2 * β - m ∧
        s ≤ cap v T d e i - z i ∧ s ≤ min (cap v T d e j - z j) (cap v T d e k - z k) := by
      refine ⟨min (1 / 4 - v {d, e} - m) (min (1 / 3 - v {d, e} - m - β)
        (min (h - v {d, e} - 2 * β - m) (min (cap v T d e i - z i)
          (min (cap v T d e j - z j) (cap v T d e k - z k))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
          (lt_min gi (lt_min gj gk))))
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))
    have f6 := min_le_left (cap v T d e j - z j) (cap v T d e k - z k)
    have f7 := min_le_right (cap v T d e j - z j) (cap v T d e k - z k)
    refine ⟨s / 3, by linarith, ?_, by linarith, by linarith, by linarith⟩
    have ct := H.hcap t
    rcases tl with tl | tl
    · have hi := rest i ti
      have hj := rest j tj
      have hk := rest k tk
      have hhi := H.hcap i
      rcases max_cases (z i + s / 3) β with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases max_cases (z j + s / 3) β with ⟨b', b''⟩ | ⟨b', b''⟩ <;>
      rcases max_cases (z k + s / 3) β with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      rw [a, b', c] <;> linarith
    · have hi := tl i
      have hj := tl j
      have hk := tl k
      rcases max_cases (z i + s / 3) β with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases max_cases (z j + s / 3) β with ⟨b', b''⟩ | ⟨b', b''⟩ <;>
      rcases max_cases (z k + s / 3) β with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      rw [a, b', c] <;> linarith
  -- fill up to the total
  obtain ⟨l, lv⟩ : ∃ l : T → ℝ, ∀ s, l s = if s = t then m else max (z s + δ) β :=
    ⟨_, fun _ => rfl⟩
  have li : l i = max (z i + δ) β := by rw [lv, if_neg ti]
  have lj : l j = max (z j + δ) β := by rw [lv, if_neg tj]
  have lk : l k = max (z k + δ) β := by rw [lv, if_neg tk]
  have lt : l t = m := by rw [lv, if_pos rfl]
  have lc : ∀ s ∈ (univ : Finset T), l s ≤ cap v T d e s := fun s _ => by
    by_cases st : s = t
    · rw [st, lt]; exact capm t
    rcases memr s st with e' | e' | e' <;> rw [e']
    · rw [li]; exact max_le di (capβ i)
    · rw [lj]; exact max_le dj (capβ j)
    · rw [lk]; exact max_le dk (capβ k)
  -- the capacities add up to at least the total
  have capsum : 1 - v {d, e} ≤ ∑ s, cap v T d e s := by
    have w : ∀ s : T, s ∉ U → v (T.erase s.1) ≤ b + ε := H.weak
    have key : ∑ s : T, v (T.erase s.1) ≤ 2 + 4 * ε := by
      have le : ∀ s : T, v (T.erase s.1) ≤ (if s ∈ U then 1 - b + ε else b + ε) := fun s => by
        by_cases c : s ∈ U
        · rw [if_pos c]; exact H.strong s c
        · rw [if_neg c]; exact w s c
      refine (sum_le_sum fun s _ => le s).trans ?_
      rw [sum_ite, sum_const, sum_const, filter_mem_eq_inter, univ_inter,
        filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
        card_univ, four, nsmul_eq_mul, nsmul_eq_mul]
      have U2 := H.U2
      have bε := H.bε
      have ε0 := H.ε0
      obtain ⟨n, hn⟩ : ∃ n, U.card = n := ⟨_, rfl⟩
      rw [hn]
      rw [hn] at U2
      interval_cases n <;> push_cast <;> linarith
    unfold cap
    rw [sum_sub_distrib, sum_const, card_univ, four, nsmul_eq_mul]
    have := H.c4
    have := H.hη
    have := H.bε
    push_cast
    linarith
  have la : ∑ s, l s ≤ 1 - v {d, e} := by rw [sum3, li, lj, lk, lt]; exact fit
  obtain ⟨x, xb, xs⟩ := fill univ l (cap v T d e) lc _ la capsum
  have zx : ∀ s, s ≠ t → z s < x s := fun s st => by
    have := (xb s (mem_univ _)).1
    rw [lv, if_neg st] at this
    linarith [le_max_left (z s + δ) β]
  have xt : m ≤ x t := by
    have := (xb t (mem_univ _)).1
    rwa [lt] at this
  refine ⟨x, xs, fun s => ⟨?_, (xb s (mem_univ _)).2⟩, B3 H t zx xs (mα.trans xt)⟩
  have := (xb s (mem_univ _)).1
  rw [lv] at this
  split_ifs at this
  · exact mβ.trans this
  · exact (le_max_right _ _).trans this

/-- At least two large coordinates: domination on the pair of the other two. -/
lemma large (H : Hyp v T d e U b ε α β h) (z : T → ℝ) (z0 : ∀ i, 0 ≤ z i) (zs : ∑ i, z i ≤ 1)
    (E : 1 < (univ.filter fun i => cap v T d e i ≤ z i).card) : ∃ x, Good v T d e β z x := by
  have p0 := H.p0
  have four := H.cardT
  set m := max α β with hm
  have mβ : β ≤ m := le_max_right _ _
  have c1 := H.c1
  have c2 := H.c2
  have c3 := H.c3
  rw [← hm] at c1 c2 c3
  have c4 := H.c4
  have hη := H.hη
  have bε := H.bε
  have β0 := H.β0
  have ε0 := H.ε0
  have capβ : ∀ t : T, β ≤ cap v T d e t := fun t => by linarith [H.capA t]
  obtain ⟨i, hi, k, hk, ik⟩ := one_lt_card.1 E
  replace hi := (mem_filter.1 hi).2
  replace hk := (mem_filter.1 hk).2
  have c2' : ((univ : Finset T) \ {i, k}).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, four, card_pair ik]
  obtain ⟨j, l, jl, er⟩ := card_eq_two.1 c2'
  have mj : j ∈ (univ : Finset T) \ {i, k} := by rw [er]; simp
  have ml : l ∈ (univ : Finset T) \ {i, k} := by rw [er]; simp
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at mj ml
  have ji : j ≠ i := mj.1
  have jk : j ≠ k := mj.2
  have li : l ≠ i := ml.1
  have lk : l ≠ k := ml.2
  have split : ∀ f : T → ℝ, ∑ s, f s = f i + f k + (f j + f l) := fun f => by
    rw [← sum_sdiff (subset_univ {i, k}), er, sum_pair jl, sum_pair ik]; ring
  have zs' := zs
  rw [split] at zs'
  have zj0 := z0 j
  have zl0 := z0 l
  -- lower bounds for the capacities
  have low : ∀ t : T, b - v {d, e} - ε ≤ cap v T d e t ∧
      (t ∉ U → 1 - v {d, e} - b - ε ≤ cap v T d e t) := fun t => by
    unfold cap
    refine ⟨?_, fun tU => by linarith [H.weak t tU]⟩
    by_cases tU : t ∈ U
    · linarith [H.strong t tU]
    · linarith [H.weak t tU]
  have p6 : 3 * v {d, e} + β + 5 * ε < b := by linarith
  -- a third large coordinate is impossible
  have three : ∀ s : T, s ≠ i → s ≠ k → z s < cap v T d e s := by
    intro s si sk
    by_contra cs
    rw [not_lt] at cs
    have le : z i + z k + z s ≤ 1 := by
      have : ∑ t ∈ ({i, k, s} : Finset T), z t ≤ ∑ t, z t :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => z0 t
      rw [sum_insert (by simp [ik, si.symm]), sum_pair sk.symm] at this
      linarith
    have U2 := H.U2
    have two : i ∉ U ∨ k ∉ U ∨ s ∉ U := by
      by_contra c
      simp only [not_or, not_not] at c
      have : ({i, k, s} : Finset T) ⊆ U := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with e' | e' | e' <;> rw [e']
        exacts [c.1, c.2.1, c.2.2]
      have := card_le_card this
      rw [card_insert_of_notMem (by simp [ik, si.symm]), card_pair sk.symm] at this
      omega
    have l1 := (low i)
    have l2 := (low k)
    have l3 := (low s)
    rcases two with c | c | c
    · have w := l1.2 c
      by_cases c' : k ∈ U
      · linarith [l2.1, l3.1]
      · have w' := l2.2 c'
        by_cases c'' : s ∈ U
        · linarith [l3.1]
        · linarith [l3.2 c'']
    · have w := l2.2 c
      by_cases c' : i ∈ U
      · linarith [l1.1, l3.1]
      · have w' := l1.2 c'
        by_cases c'' : s ∈ U
        · linarith [l3.1]
        · linarith [l3.2 c'']
    · have w := l3.2 c
      by_cases c' : i ∈ U
      · linarith [l1.1, l2.1]
      · have w' := l1.2 c'
        by_cases c'' : k ∈ U
        · linarith [l2.1]
        · linarith [l2.2 c'']
  have zj := three j ji jk
  have zl := three l li lk
  have zjl : z j + z l ≤ 1 - cap v T d e i - cap v T d e k := by linarith
  -- the pair worth
  have Hlow : b - ε - v {d, e} ≤ v {d, j.1, l.1} - v {d, e} := by
    linarith [H.dpairs j l jl]
  have twoβ : 2 * β < b - ε - v {d, e} := by
    by_cases c : β ≤ 2 * v {d, e} + 4 * ε
    · linarith
    · rw [not_le] at c
      linarith
  obtain ⟨W, hW, zW, bW, cW, dW⟩ : ∃ W : ℝ, W ≤ v {d, j.1, l.1} - v {d, e} ∧ z j + z l + β < W ∧
      2 * β < W ∧ W + 2 * β ≤ 1 - v {d, e} ∧
      1 - v {d, e} - cap v T d e i - cap v T d e k ≤ W := by
    have key : ∀ W : ℝ, W ≤ v {d, j.1, l.1} - v {d, e} → z j + z l + β < W → 2 * β < W →
        1 - v {d, e} - cap v T d e i - cap v T d e k ≤ W →
        ∃ W : ℝ, W ≤ v {d, j.1, l.1} - v {d, e} ∧ z j + z l + β < W ∧ 2 * β < W ∧
          W + 2 * β ≤ 1 - v {d, e} ∧
          1 - v {d, e} - cap v T d e i - cap v T d e k ≤ W := by
      intro W a c f g
      have g' : 1 - v {d, e} - cap v T d e i - cap v T d e k ≤ 1 - v {d, e} - 2 * β := by
        linarith [capβ i, capβ k]
      refine ⟨min W (1 - v {d, e} - 2 * β), (min_le_left _ _).trans a, lt_min c ?_,
        lt_min f (by linarith), by linarith [min_le_right W (1 - v {d, e} - 2 * β)],
        le_min g g'⟩
      -- `z j + z l + β` is below the total less `2 β`
      have hi' := H.hcap i
      have hk' := H.hcap k
      linarith
    by_cases Uik : U = {i, k}
    · have U2 : U.card = 2 := by rw [Uik, card_pair ik]
      have hi' := H.hcap i
      have hk' := H.hcap k
      have jU : j ∉ U := by rw [Uik]; simp [ji, jk]
      have lU : l ∉ U := by rw [Uik]; simp [li, lk]
      rcases H.SW U2 with ⟨S, bp⟩ | Wc
      · refine key (1 - b - ε - v {d, e}) (by linarith [S j l jU lU jl]) ?_ (by linarith) ?_
        · have := (low i).1
          have := (low k).1
          linarith
        · have := (low k).1
          linarith
      · exact key (b - ε - v {d, e}) Hlow (by linarith) twoβ (by linarith)
    · have out : i ∉ U ∨ k ∉ U := by
        by_contra c
        rw [not_or, not_not, not_not] at c
        have sub : ({i, k} : Finset T) ⊆ U := by
          intro t ht
          rcases mem_insert.1 ht with e' | ht
          · rw [e']; exact c.1
          · rw [mem_singleton.1 ht]; exact c.2
        exact Uik (eq_of_subset_of_card_le sub (by rw [card_pair ik]; exact H.U2)).symm
      have sum : 1 - cap v T d e i - cap v T d e k ≤ 2 * v {d, e} + 2 * ε := by
        have w : ∀ s t : T, s ∉ U →
            1 - cap v T d e s - cap v T d e t ≤ 2 * v {d, e} + 2 * ε := by
          intro s t sU
          have a : v (T.erase s.1) ≤ b + ε := H.weak s sU
          have c : v (T.erase t.1) ≤ 1 - b + ε := by
            by_cases tU : t ∈ U
            · exact H.strong t tU
            · linarith [H.weak t tU]
          unfold cap
          linarith
        rcases out with c | c
        · exact w i k c
        · linarith [w k i c]
      exact key (b - ε - v {d, e}) Hlow (by linarith) twoβ (by linarith)
  -- the margin
  obtain ⟨δ, δ0, f1, f2, f3, f4⟩ : ∃ δ : ℝ, 0 < δ ∧ z j + z l + β + 2 * δ ≤ W ∧
      2 * β + 2 * δ ≤ W ∧ z j + δ ≤ cap v T d e j ∧ z l + δ ≤ cap v T d e l := by
    refine ⟨min ((W - (z j + z l + β)) / 2) (min ((W - 2 * β) / 2)
      (min (cap v T d e j - z j) (cap v T d e l - z l))), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
    · have := min_le_left ((W - (z j + z l + β)) / 2) (min ((W - 2 * β) / 2)
        (min (cap v T d e j - z j) (cap v T d e l - z l)))
      linarith
    · have := (min_le_right ((W - (z j + z l + β)) / 2) _).trans
        (min_le_left ((W - 2 * β) / 2) (min (cap v T d e j - z j) (cap v T d e l - z l)))
      linarith
    · have := (min_le_right ((W - (z j + z l + β)) / 2) _).trans
        ((min_le_right ((W - 2 * β) / 2) _).trans
          (min_le_left (cap v T d e j - z j) (cap v T d e l - z l)))
      linarith
    · have := (min_le_right ((W - (z j + z l + β)) / 2) _).trans
        ((min_le_right ((W - 2 * β) / 2) _).trans
          (min_le_right (cap v T d e j - z j) (cap v T d e l - z l)))
      linarith
  obtain ⟨lj, hlj⟩ : ∃ a, a = max (z j + δ) β := ⟨_, rfl⟩
  obtain ⟨ll, hll⟩ : ∃ a, a = max (z l + δ) β := ⟨_, rfl⟩
  have ljW : lj + ll ≤ W := by
    rcases max_cases (z j + δ) β with ⟨a, -⟩ | ⟨a, -⟩ <;>
    rcases max_cases (z l + δ) β with ⟨c, -⟩ | ⟨c, -⟩ <;>
    rw [hlj, hll, a, c] <;> linarith
  have ljc : lj ≤ cap v T d e j := hlj ▸ max_le f3 (capβ j)
  have llc : ll ≤ cap v T d e l := hll ▸ max_le f4 (capβ l)
  have capsum : 1 - v {d, e} ≤
      cap v T d e i + cap v T d e k + (cap v T d e j + cap v T d e l) := by
    have key : v (T.erase i.1) + v (T.erase k.1) + (v (T.erase j.1) + v (T.erase l.1)) ≤
        2 + 4 * ε := by
      rw [← split fun s : T => v (T.erase s.1)]
      have le : ∀ s : T, v (T.erase s.1) ≤ (if s ∈ U then 1 - b + ε else b + ε) := fun s => by
        by_cases c : s ∈ U
        · rw [if_pos c]; exact H.strong s c
        · rw [if_neg c]; exact H.weak s c
      refine (sum_le_sum fun s _ => le s).trans ?_
      rw [sum_ite, sum_const, sum_const, filter_mem_eq_inter, univ_inter,
        filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
        card_univ, four, nsmul_eq_mul, nsmul_eq_mul]
      have U2 := H.U2
      obtain ⟨n, hn⟩ : ∃ n, U.card = n := ⟨_, rfl⟩
      rw [hn]
      rw [hn] at U2
      interval_cases n <;> push_cast <;> linarith
    unfold cap
    linarith
  -- the two small players
  obtain ⟨s, hs⟩ : ∃ s, s = max (lj + ll) (1 - v {d, e} - cap v T d e i - cap v T d e k) :=
    ⟨_, rfl⟩
  have s1 : lj + ll ≤ s := hs ▸ le_max_left _ _
  have s2 : 1 - v {d, e} - cap v T d e i - cap v T d e k ≤ s := hs ▸ le_max_right _ _
  have s3 : s ≤ W := by
    rw [hs]
    exact max_le ljW dW
  have s4 : s ≤ cap v T d e j + cap v T d e l := by
    rw [hs]
    exact max_le (by linarith) (by linarith)
  obtain ⟨x, xb, xs⟩ := fill ({j, l} : Finset T) (fun t => if t = j then lj else ll)
    (cap v T d e) (fun t ht => by
      rcases mem_insert.1 ht with e' | ht
      · rw [e', if_pos rfl]; exact ljc
      · rw [mem_singleton.1 ht, if_neg jl.symm]; exact llc) s
    (by rw [sum_pair jl, if_pos rfl, if_neg jl.symm]; exact s1) (by rw [sum_pair jl]; exact s4)
  obtain ⟨y, yb, ys⟩ := fill ({i, k} : Finset T) (fun _ => β) (cap v T d e)
    (fun t _ => capβ t) (1 - v {d, e} - s)
    (by rw [sum_pair ik]; linarith) (by rw [sum_pair ik]; linarith)
  have xj := xb j (by simp)
  have xl := xb l (by simp)
  have yi := yb i (by simp)
  have yk := yb k (by simp)
  rw [if_pos rfl] at xj
  rw [if_neg jl.symm] at xl
  rw [sum_pair jl] at xs
  rw [sum_pair ik] at ys
  obtain ⟨u, hu⟩ : ∃ u : T → ℝ, ∀ t, u t = if t = j ∨ t = l then x t else y t :=
    ⟨_, fun _ => rfl⟩
  have uj : u j = x j := by rw [hu, if_pos (Or.inl rfl)]
  have ul : u l = x l := by rw [hu, if_pos (Or.inr rfl)]
  have ui : u i = y i := by rw [hu, if_neg (by simp [ji.symm, li.symm])]
  have uk : u k = y k := by rw [hu, if_neg (by simp [jk.symm, lk.symm])]
  have us : ∑ t, u t = 1 - v {d, e} := by rw [split, ui, uk, uj, ul]; linarith
  have zj' : z j + δ ≤ lj := hlj ▸ le_max_left _ _
  have zl' : z l + δ ≤ ll := hll ▸ le_max_left _ _
  have βj : β ≤ lj := hlj ▸ le_max_right _ _
  have βl : β ≤ ll := hll ▸ le_max_right _ _
  refine ⟨u, us, fun t => ?_, B2 H j l jl (by rw [uj]; linarith [xj.1])
    (by rw [ul]; linarith [xl.1]) (by rw [uj, ul]; linarith)⟩
  have mem : t = i ∨ t = k ∨ t = j ∨ t = l := by
    by_cases c : t = i ∨ t = k
    · rcases c with c | c
      exacts [Or.inl c, Or.inr (Or.inl c)]
    have : t ∈ (univ : Finset T) \ {i, k} := by simpa [not_or] using c
    rw [er, mem_insert, mem_singleton] at this
    exact Or.inr (Or.inr this)
  rcases mem with e' | e' | e' | e' <;> rw [e']
  · rw [ui]; exact yi
  · rw [uk]; exact yk
  · rw [uj]; exact ⟨βj.trans xj.1, xj.2⟩
  · rw [ul]; exact ⟨βl.trans xl.1, xl.2⟩

/-- **Section 18.1**. -/
theorem solvable (H : Hyp v T d e U b ε α β h) : Solvable v := by
  have p0 := H.p0
  have four := H.cardT
  have dT : d ∉ T := mem_compl.1 (by rw [H.hTc]; simp)
  have eT : e ∉ T := mem_compl.1 (by rw [H.hTc]; simp)
  have pos : ∀ S : Finset N, 0 ≤ v S := by
    intro S
    have empty : v ∅ = 0 := by
      have := H.cs ∅
      rw [compl_empty] at this
      linarith
    induction S using Finset.induction with
    | empty => exact empty.ge
    | insert a S ha ih =>
      have := H.sa {a} S (by simpa using ha)
      rw [H.zero, ← insert_eq] at this
      linarith
  have qv : q v T (pay v d e) = 1 - v {d, e} := by
    unfold q pay
    rw [H.one, H.hTc, sum_pair H.de, if_pos rfl, if_neg H.de.symm, add_zero]
  have subU : sub v T (pay v d e) univ = 1 - v {d, e} := by
    unfold sub; rw [if_pos rfl, qv]
  have subP : ∀ P : Finset T, P ≠ univ → sub v T (pay v d e) P =
      v (P.map (Function.Embedding.subtype _)) := fun P hP => by
    unfold sub restrict; rw [if_neg hP]
  have nu : ∀ P : Finset T, P.card < 4 → P ≠ univ := fun P hP c => by
    rw [c, card_univ, four] at hP; omega
  have img1 : ∀ i : T, sub v T (pay v d e) {i} = 0 := fun i => by
    rw [subP _ (nu _ (by simp)), map_singleton]
    exact H.zero _
  have img2 : ∀ i j : T, sub v T (pay v d e) {i, j} = v {i.1, j.1} := fun i j => by
    rw [subP _ (nu _ (card_le_two.trans_lt (by decide))), Hyp.img H]
  have img3 : ∀ r : T, sub v T (pay v d e) (univ.erase r) = v (T.erase r.1) := fun r => by
    rw [subP _ (nu _ (by rw [card_erase_of_mem (mem_univ _), card_univ, four]; decide)),
      erase_map]
  have mm : ∀ i : T, VNM.FourD.m (sub v T (pay v d e)) i = cap v T d e i := fun i => by
    unfold VNM.FourD.m cap
    rw [subU, img3]
  -- the reduced game satisfies the hypothesis of Theorem D
  have D : VNM.FourD.Hyp (sub v T (pay v d e)) := by
    refine ⟨img1, fun i j _ => ?_, fun i j r ij ri rj => ?_, fun i j ij => ?_⟩
    · rw [img2]; exact pos _
    · rw [img2, img3]
      have s : ({i.1, j.1} : Finset N) ⊆ T.erase r.1 := by
        intro t ht
        rcases mem_insert.1 ht with e' | ht
        · rw [e']; exact mem_erase.2 ⟨fun c => ri (Subtype.ext c.symm), i.2⟩
        · rw [mem_singleton.1 ht]; exact mem_erase.2 ⟨fun c => rj (Subtype.ext c.symm), j.2⟩
      have := H.sa {i.1, j.1} (T.erase r.1 \ {i.1, j.1}) disjoint_sdiff
      rw [union_sdiff_of_subset s] at this
      linarith [pos (T.erase r.1 \ {i.1, j.1})]
    · rw [img2, mm]
      exact (H.pairs i j ij).trans (H.capA i)
  have red : Solvable (sub v T (pay v d e)) :=
    four_solvable _ four (Or.inl D)
  have trap : Trap v T d e := by
    intro z z0 zs
    rw [H.one] at zs
    obtain ⟨x, xs, xb, Bx⟩ : ∃ x, Good v T d e β z x := by
      by_cases E : (univ.filter fun i => cap v T d e i ≤ z i).card ≤ 1
      · exact small H z z0 zs.le E
      · exact large H z z0 zs.le (not_le.1 E)
    have xc : ∀ P : Finset T, sub v T (pay v d e) P ≤ ∑ i ∈ P, x i := by
      intro P
      have le4 : P.card ≤ 4 := by rw [← four]; exact card_le_univ P
      obtain ⟨n, hn⟩ : ∃ n, P.card = n := ⟨_, rfl⟩
      have n4 : n ≤ 4 := hn ▸ le4
      interval_cases n
      · rw [card_eq_zero.1 hn, sum_empty, subP _ (nu _ (by simp)), map_empty]
        have := H.cs ∅
        rw [compl_empty] at this
        linarith
      · obtain ⟨a, e'⟩ := card_eq_one.1 hn
        rw [e', sum_singleton, img1]
        linarith [(xb a).1, H.β0]
      · obtain ⟨a, c, ac, e'⟩ := card_eq_two.1 hn
        rw [e', sum_pair ac, img2]
        linarith [(xb a).1, (xb c).1, H.pairs a c ac]
      · have c1 : Pᶜ.card = 1 := by rw [card_compl, four, hn]
        obtain ⟨r, er⟩ := card_eq_one.1 c1
        have e' : P = univ.erase r := by
          rw [← compl_compl P, er, ← compl_singleton]
        have sp := sum_erase_add univ x (mem_univ r)
        have := (xb r).2
        unfold cap at this
        rw [e', img3]
        linarith
      · have e' : P = univ := eq_univ_of_card _ (by rw [hn, four])
        rw [e', subU, xs]
    have xI : x ∈ imputations (sub v T (pay v d e)) := by
      refine ⟨by rw [subU, xs], fun i => ?_⟩
      rw [img1]; linarith [(xb i).1, H.β0]
    refine ⟨x, xI, Bx, fun x' _ dom => ?_⟩
    obtain ⟨S, ne, le, lt⟩ := dom
    have := sum_lt_sum_of_nonempty ne lt
    linarith [xc S]
  exact joined v T d e H.zero H.sa H.cs (card_pos.1 (by rw [H.four]; decide)) H.de H.hTc trap red

/-- **Section 18.1 as stated**: `U` non-empty, `h` the smallest capacity over `U`. -/
theorem solvable_of_U (hU : U.Nonempty)
    (low : ∀ t ∈ U, 1 - b - ε ≤ v (T.erase t.1))
    (H : ∀ h, h = U.inf' hU (cap v T d e) → (∀ t : T, h ≤ cap v T d e t) →
      h ≤ b + ε - v {d, e} → Hyp v T d e U b ε α β h)
    (weak : ∀ t ∉ U, v (T.erase t.1) ≤ b + ε) (bε : b + ε ≤ 1 / 2) : Solvable v := by
  obtain ⟨u, hu⟩ := id hU
  have le : U.inf' hU (cap v T d e) ≤ b + ε - v {d, e} := by
    refine (inf'_le _ hu).trans ?_
    have := low u hu
    unfold cap
    linarith
  refine solvable (H _ rfl (fun t => ?_) le)
  by_cases tU : t ∈ U
  · exact inf'_le _ tU
  · have := weak t tU
    refine le.trans ?_
    unfold cap
    linarith

/-! ## A member -/

/-- Worths in twentieths: pairs `1`, triples with player `0` are `14`, the other triples `6`. -/
def twentieths (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then 1
  else if S.card = 3 then (if 0 ∈ S then 14 else 6)
  else if S.card = 4 then 19
  else 20

noncomputable def member : Finset (Fin 6) → ℝ := fun S => (twentieths S : ℝ) / 20

set_option maxRecDepth 100000 in
lemma tw_add : ∀ S U : Finset (Fin 6), Disjoint S U →
    twentieths S + twentieths U ≤ twentieths (S ∪ U) := by
  decide

lemma tw_compl : ∀ S : Finset (Fin 6), twentieths S + twentieths Sᶜ = twentieths univ := by
  decide

/-- The member satisfies the hypotheses (with `U` empty), hence is solvable. -/
theorem member_solvable : Solvable member := by
  have val : ∀ (S : Finset (Fin 6)) (n : ℕ), twentieths S = n → member S = n / 20 :=
    fun S n h => by unfold member; rw [h]
  have T4 : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 := by decide
  have p : member {0, 1} = 1 / 20 := by rw [val _ 1 (by decide)]; norm_num
  have tri : ∀ t ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
      member (({2, 3, 4, 5} : Finset (Fin 6)).erase t) = 6 / 20 := fun t ht => by
    have : ∀ t ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        twentieths (({2, 3, 4, 5} : Finset (Fin 6)).erase t) = 6 := by decide
    rw [val _ 6 (this t ht)]; norm_num
  have cp : ∀ t : ({2, 3, 4, 5} : Finset (Fin 6)),
      cap member {2, 3, 4, 5} 0 1 t = 13 / 20 := fun t => by
    unfold cap; rw [p, tri t.1 t.2]; norm_num
  refine solvable (T := {2, 3, 4, 5}) (d := 0) (e := 1) (U := ∅) (b := 6 / 20) (ε := 0)
    (α := 1 / 20) (β := 1 / 40) (h := 5 / 20) ?_
  refine ⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, by decide, by decide, T4, le_rfl,
    by norm_num, by norm_num, by norm_num, fun s t st => ?_, fun t => ?_, fun t => ?_,
    fun t ht => absurd ht (notMem_empty _), fun t _ => ?_, fun j l jl => ?_, by simp,
    fun t => ?_, ?_, ?_, ?_, ?_, ?_, fun c => absurd c (by simp)⟩
  · rw [val _ 0 (by unfold twentieths; rw [if_pos (by rw [card_singleton])])]; norm_num
  · unfold member
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tw_add S U dis) (by norm_num)
  · unfold member
    rw [← add_div]
    congr 1
    exact_mod_cast tw_compl S
  · rw [val univ 20 (by decide)]; norm_num
  · have : ∀ s t : Fin 6, s ≠ t → twentieths {s, t} = 1 := by decide
    rw [val _ 1 (this _ _ fun c => st (Subtype.ext c))]; norm_num
  · rw [cp]; norm_num
  · have : ∀ t ∈ ({2, 3, 4, 5} : Finset (Fin 6)), twentieths {1, t} = 1 := by decide
    rw [val _ 1 (this t.1 t.2)]; norm_num
  · rw [tri t.1 t.2]; norm_num
  · have : ∀ j ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ∀ l ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        j ≠ l → twentieths {0, j, l} = 14 := by decide
    rw [val _ 14 (this j.1 j.2 l.1 l.2 fun c => jl (Subtype.ext c))]; norm_num
  · rw [cp]; norm_num
  all_goals rw [p]; norm_num

end VNM.Large

#print axioms VNM.Large.solvable
#print axioms VNM.Large.solvable_of_U
#print axioms VNM.Large.member_solvable
