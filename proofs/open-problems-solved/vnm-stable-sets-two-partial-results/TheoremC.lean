import Theorem6

/-!
FOURPLAYER-frozen-v4, Theorem C: one player `p` fixed at `m p`, the core of a convex three-player rest.
Deduced from the generalised Theorem 6. Superadditivity is not assumed; see `Hyp`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace VNM.Four

open VNM.Product

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (p : N)

/-- `t i = v (N - i)`. -/
def t (i : N) : ℝ := v (univ.erase i)
/-- `m i = v N - t i`. -/
def m (i : N) : ℝ := v univ - t v i
/-- `H j = v {p, j} - m p`. -/
def H (j : N) : ℝ := v {p, j} - m v p
/-- `M j = t p - v (N - p - j)`, the second pair being the other two players. -/
def M (j : N) : ℝ := t v p - v ((univ.erase p).erase j)

/-- The hypotheses used: no full superadditivity. -/
structure Hyp : Prop where
  empty : v ∅ = 0
  single : ∀ i, v {i} = 0
  /-- `v (N - i) ≤ v N` -/
  top : ∀ i, v (univ.erase i) ≤ v univ
  /-- the two complementary pairs through `p` -/
  compl : ∀ j, j ≠ p → v {p, j} + v ((univ.erase p).erase j) ≤ v univ
  /-- the pairs of `T = N - p` are non-negative -/
  nonneg : ∀ j k, j ≠ k → j ≠ p → k ≠ p → 0 ≤ v {j, k}
  /-- `v|T` is convex -/
  convex : ∀ j k l, j ≠ k → j ≠ l → k ≠ l → j ≠ p → k ≠ p → l ≠ p →
    v {j, k} + v {j, l} ≤ v (univ.erase p)

/-- The set of the theorem. -/
def W : Set (N → ℝ) :=
  {x | x p = m v p ∧ ∑ i ∈ univ.erase p, x i = t v p ∧ ∀ j, j ≠ p → 0 ≤ x j ∧ x j ≤ M v p j}

/-- A vector `z` on `T` that makes the set unstable. -/
def Bad (z : N → ℝ) : Prop :=
  (∀ j, j ≠ p → 0 ≤ z j) ∧ t v p < ∑ i ∈ univ.erase p, z i ∧ ∑ i ∈ univ.erase p, z i ≤ v univ ∧
  (∀ j k, j ≠ k → j ≠ p → k ≠ p → v {j, k} ≤ z j + z k) ∧ (∀ j, j ≠ p → H v p j ≤ z j) ∧
  ∀ j k l, j ≠ k → j ≠ l → k ≠ l → j ≠ p → k ≠ p → l ≠ p →
    M v p l < m v l ∨ M v p j ≤ z j ∨ M v p k ≤ z k ∨ t v p - m v l ≤ z j + z k

variable {v p}

lemma card_T (h4 : Fintype.card N = 4) : (univ.erase p).card = 3 := by
  rw [card_erase_of_mem (mem_univ p), card_univ, h4]

lemma three (h4 : Fintype.card N = 4) {j : N} (jp : j ≠ p) :
    ∃ k l, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ k ≠ p ∧ l ≠ p ∧ univ.erase p = {j, k, l} ∧
      (univ.erase p).erase j = {k, l} := by
  have jT : j ∈ univ.erase p := mem_erase.2 ⟨jp, mem_univ _⟩
  obtain ⟨k, l, kl, h⟩ := card_eq_two.1 (show ((univ.erase p).erase j).card = 2 by
    rw [card_erase_of_mem jT, card_T h4])
  have mk : k ∈ (univ.erase p).erase j := by rw [h]; simp
  have ml : l ∈ (univ.erase p).erase j := by rw [h]; simp
  exact ⟨k, l, (mem_erase.1 mk).1.symm, (mem_erase.1 ml).1.symm, kl,
    (mem_erase.1 (mem_erase.1 mk).2).1, (mem_erase.1 (mem_erase.1 ml).2).1,
    by rw [← h, insert_erase jT], h⟩

lemma sum3 {j k l : N} (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (f : N → ℝ) :
    ∑ i ∈ {j, k, l}, f i = f j + f k + f l := by
  rw [sum_insert (by simp [jk, jl]), sum_pair kl, add_assoc]

/-- A core point from its three coordinates. -/
lemma core_point (h4 : Fintype.card N = 4) {j k l : N} (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (hT : univ.erase p = {j, k, l}) (a b c : ℝ) (sum : a + b + c = t v p) (a0 : 0 ≤ a)
    (aM : a ≤ t v p - v {k, l}) (b0 : 0 ≤ b) (bM : b ≤ t v p - v {j, l}) (c0 : 0 ≤ c)
    (cM : c ≤ t v p - v {j, k}) :
    ∃ x : N → ℝ, x ∈ W v p ∧ x j = a ∧ x k = b ∧ x l = c := by
  set x : N → ℝ := fun i => if i = p then m v p else if i = j then a else if i = k then b else c
    with hx
  have mem : ∀ i ∈ ({j, k, l} : Finset N), i ≠ p := fun i hi => by
    rw [← hT] at hi; exact (mem_erase.1 hi).1
  have jp := mem j (by simp)
  have kp := mem k (by simp)
  have lp := mem l (by simp)
  have xj : x j = a := by simp only [hx, if_neg jp, if_true]
  have xk : x k = b := by simp only [hx, if_neg kp, if_neg jk.symm, if_true]
  have xl : x l = c := by simp only [hx, if_neg lp, if_neg jl.symm, if_neg kl.symm]
  have Mj : M v p j = t v p - v {k, l} := by
    unfold M
    rw [hT, erase_insert (by simp [jk, jl])]
  have Mk : M v p k = t v p - v {j, l} := by
    unfold M
    rw [hT, insert_comm, erase_insert (by simp [jk.symm, kl])]
  have Ml : M v p l = t v p - v {j, k} := by
    unfold M
    rw [hT, show ({j, k, l} : Finset N) = {l, j, k} by
      rw [pair_comm k l, insert_comm], erase_insert (by simp [jl.symm, kl.symm])]
  refine ⟨x, ⟨by simp [hx], ?_, fun i ip => ?_⟩, xj, xk, xl⟩
  · rw [hT, sum3 jk jl kl, xj, xk, xl, sum]
  · have : i ∈ ({j, k, l} : Finset N) := hT ▸ mem_erase.2 ⟨ip, mem_univ _⟩
    simp only [mem_insert, mem_singleton] at this
    rcases this with e | e | e <;> rw [e]
    · rw [xj, Mj]; exact ⟨a0, aM⟩
    · rw [xk, Mk]; exact ⟨b0, bM⟩
    · rw [xl, Ml]; exact ⟨c0, cM⟩

/-- **Theorem C**. -/
theorem theoremC (h4 : Fintype.card N = 4) (h : Hyp v p) :
    IsStable v (W v p) ↔ (m v p = 0 ∨ ¬ ∃ z, Bad v p z) := by
  set T : Finset N := univ.erase p with hTd
  set c : N → ℝ := fun _ => m v p with hc
  have Tc : Tᶜ = {p} := by rw [hTd, compl_erase, compl_univ, insert_empty_eq]
  have q_eq : q v T c = t v p := by
    unfold q; rw [Tc, sum_singleton]; simp only [hc, m]; ring
  have vT : v T = t v p := rfl
  have mp : 0 ≤ m v p := sub_nonneg.2 (h.top p)
  have T3 : T.card = 3 := card_T h4
  have TN : T.Nonempty := card_pos.1 (by omega)
  have memT : ∀ i, i ∈ T ↔ i ≠ p := fun i => by simp [hTd]
  -- facts on `T`
  have tp : ∀ j k : N, j ≠ k → j ≠ p → k ≠ p → v {j, k} ≤ t v p := by
    intro j k jk jp kp
    obtain ⟨a, b, ja, jb, ab, ap, bp, hT, he⟩ := three h4 jp
    have : k ∈ (univ.erase p).erase j := mem_erase.2 ⟨jk.symm, (memT k).2 kp⟩
    rw [he, mem_insert, mem_singleton] at this
    rcases this with e | e <;> rw [e]
    · have := h.convex j a b ja jb ab jp ap bp
      have := h.nonneg j b jb jp bp
      unfold t; linarith
    · have := h.convex j a b ja jb ab jp ap bp
      have := h.nonneg j a ja jp ap
      unfold t; linarith
  obtain ⟨j0, hj0⟩ := TN
  have t0 : 0 ≤ t v p := by
    have j0p := (memT j0).1 hj0
    obtain ⟨k, l, jk, -, -, kp, -, -, -⟩ := three h4 j0p
    exact le_trans (h.nonneg j0 k jk j0p kp) (tp j0 k jk j0p kp)
  -- the game on `T` and its core
  set w := sub v T c with hw
  have wT : w univ = t v p := by rw [← q_eq]; exact if_pos rfl
  have wS : ∀ P : Finset T, P ≠ univ → w P = v (P.map (Function.Embedding.subtype _)) :=
    fun P hP => if_neg hP
  have card_univT : (univ : Finset T).card = 3 := by rw [card_univ, Fintype.card_coe, T3]
  have nu : ∀ P : Finset T, P.card ≠ 3 → P ≠ univ := fun P hP e => hP (e ▸ card_univT)
  have sumT : ∀ f : N → ℝ, ∑ i : T, f i.1 = ∑ i ∈ T, f i := fun f => sum_coe_sort T f
  -- membership in the core in terms of the coordinates on `N`
  have toW : ∀ y : N → ℝ, y p = m v p → ((fun i : T => y i.1) ∈ core w ↔ y ∈ W v p) := by
    intro y yp
    constructor
    · intro hy
      have s : ∑ i ∈ T, y i = t v p := by rw [← sumT]; exact hy.1.1.trans wT
      refine ⟨yp, s, fun j jp => ?_⟩
      have jT := (memT j).2 jp
      have nn : ∀ i ∈ T, 0 ≤ y i := fun i hi => by
        have h1 := hy.1.2 ⟨i, hi⟩
        rwa [wS _ (nu _ (by simp)), map_singleton, h.single] at h1
      refine ⟨nn j jT, ?_⟩
      obtain ⟨k, l, jk, jl, kl, kp, lp, hT, he⟩ := three h4 jp
      have kT := (memT k).2 kp
      have lT := (memT l).2 lp
      have kl' : (⟨k, kT⟩ : T) ≠ ⟨l, lT⟩ := fun e => kl (Subtype.ext_iff.1 e)
      have h2 := hy.2 {⟨k, kT⟩, ⟨l, lT⟩}
      rw [wS _ (nu _ (by rw [card_pair kl']; omega)), map_insert, map_singleton, sum_pair kl'] at h2
      rw [hTd, hT, sum3 jk jl kl] at s
      unfold M
      rw [he]
      simp only [Function.Embedding.subtype_apply] at h2
      linarith
    · rintro ⟨-, s, hb⟩
      refine ⟨⟨(sumT y).trans (s.trans wT.symm), fun i => ?_⟩, fun P => ?_⟩
      · rw [wS _ (nu _ (by simp)), map_singleton, h.single]
        exact (hb i.1 ((memT _).1 i.2)).1
      · have le3 : P.card ≤ 3 := card_univT ▸ card_le_univ P
        rcases (show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 by omega) with e | e | e | e
        · rw [card_eq_zero.1 e, wS _ (nu _ (by simp)), map_empty, h.empty, sum_empty]
        · obtain ⟨i, rfl⟩ := card_eq_one.1 e
          rw [wS _ (nu _ (by omega)), map_singleton, h.single, sum_singleton]
          exact (hb i.1 ((memT _).1 i.2)).1
        · obtain ⟨a, b, ab, rfl⟩ := card_eq_two.1 e
          have ab' : a.1 ≠ b.1 := fun x => ab (Subtype.ext x)
          have ap := (memT _).1 a.2
          have bp := (memT _).1 b.2
          rw [wS _ (nu _ (by omega)), map_insert, map_singleton, sum_pair ab]
          simp only [Function.Embedding.subtype_apply]
          obtain ⟨k, l, ak, al, kl, kp, lp, hT, he⟩ := three h4 ap
          have : b.1 ∈ (univ.erase p).erase a.1 := mem_erase.2 ⟨ab'.symm, b.2⟩
          rw [he, mem_insert, mem_singleton] at this
          rw [hT, sum3 ak al kl] at s
          rcases this with f | f <;> rw [f]
          · have h1 := (hb l lp).2
            have : M v p l = t v p - v {a.1, k} := by
              unfold M
              rw [hT, show ({a.1, k, l} : Finset N) = {l, a.1, k} by
                rw [pair_comm k l, insert_comm], erase_insert (by simp [al.symm, kl.symm])]
            linarith
          · have h1 := (hb k kp).2
            have : M v p k = t v p - v {a.1, l} := by
              unfold M
              rw [hT, insert_comm, erase_insert (by simp [ak.symm, kl])]
            linarith
        · have : P = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univT, e])
          rw [this, wT, sumT, s]
  have set_eq : lifted T c (core w) = W v p := by
    ext y
    have off : (∀ d ∉ T, y d = c d) ↔ y p = m v p := by
      constructor
      · intro a; exact a p (by simp [hTd])
      · intro a d hd
        have : d = p := by simpa [hTd] using hd
        rw [this]; exact a
    constructor
    · rintro ⟨a, b⟩
      exact (toW y (off.1 a)).1 b
    · intro a
      exact ⟨off.2 a.1, (toW y a.1).2 a⟩
  -- a violated pair is dominated from the core
  have viaPair : ∀ z : N → ℝ, (∀ j, j ≠ p → 0 ≤ z j) → ∀ j k, j ≠ k → j ≠ p → k ≠ p →
      z j + z k < v {j, k} → ∃ x ∈ W v p, x j + x k ≤ v {j, k} ∧ z j < x j ∧ z k < x k := by
    intro z z0 j k jk jp kp lt
    obtain ⟨a, b, ja, jb, ab, ap, bp, hT, he⟩ := three h4 jp
    have : k ∈ (univ.erase p).erase j := mem_erase.2 ⟨jk.symm, (memT k).2 kp⟩
    rw [he, mem_insert, mem_singleton] at this
    obtain ⟨l, jl, kl, lp, hT'⟩ : ∃ l, j ≠ l ∧ k ≠ l ∧ l ≠ p ∧ univ.erase p = {j, k, l} := by
      rcases this with e | e
      · exact ⟨b, jb, e ▸ ab, bp, e ▸ hT⟩
      · refine ⟨a, ja, e ▸ ab.symm, ap, ?_⟩
        rw [hT, e, pair_comm]
    have c1 := h.convex j k l jk jl kl jp kp lp
    have c2 := h.convex k j l jk.symm kl jl kp jp lp
    rw [pair_comm k j] at c2
    have n1 := h.nonneg j l jl jp lp
    have n2 := h.nonneg k l kl kp lp
    have zj := z0 j jp
    have zk := z0 k kp
    have vjk := tp j k jk jp kp
    have vjk0 := h.nonneg j k jk jp kp
    unfold t at vjk
    set g := (v {j, k} - z j - z k) / 2 with hg
    have g0 : 0 < g := by rw [hg]; linarith
    obtain ⟨x, xW, xj, xk, -⟩ := core_point (v := v) (p := p) h4 jk jl kl hT' (z j + g)
      (z k + g) (t v p - v {j, k}) (by rw [hg]; ring) (by linarith)
      (by unfold t; rw [hg]; linarith) (by linarith) (by unfold t; rw [hg]; linarith)
      (by unfold t; linarith) le_rfl
    refine ⟨x, xW, ?_, by rw [xj]; linarith, by rw [xk]; linarith⟩
    rw [xj, xk, hg]; linarith
  have Cstable : IsStable w (core w) := by
    apply isStable_of (show core w ⊆ imputations w from fun x hx => hx.1)
    · rintro x hx y hy ⟨S, ne, le, lt⟩
      have := sum_lt_sum_of_nonempty ne lt
      linarith [hy.2 S]
    · intro y hy hn
      have y0 : ∀ i : T, 0 ≤ y i := fun i => by
        have h1 := hy.2 i
        rwa [wS _ (nu _ (by simp)), map_singleton, h.single] at h1
      set z : N → ℝ := fun i => if hi : i ∈ T then y ⟨i, hi⟩ else m v p with hz
      have zT : ∀ i : T, z i.1 = y i := fun i => by simp only [hz, dif_pos i.2, Subtype.coe_eta]
      have zres : (fun i : T => z i.1) = y := funext zT
      have zp : z p = m v p := by simp [hz, hTd]
      have z0 : ∀ j, j ≠ p → 0 ≤ z j := fun j jp => by
        rw [show z j = y ⟨j, (memT j).2 jp⟩ from zT ⟨j, (memT j).2 jp⟩]; exact y0 _
      have zs : ∑ i ∈ T, z i = t v p := by rw [← sumT, zres]; exact hy.1.trans wT
      have : ∃ j k, j ≠ k ∧ j ≠ p ∧ k ≠ p ∧ z j + z k < v {j, k} := by
        by_contra hc'
        push Not at hc'
        refine hn (zres ▸ (toW z zp).2 ⟨zp, zs, fun j jp => ⟨z0 j jp, ?_⟩⟩)
        obtain ⟨k, l, jk, jl, kl, kp, lp, hT, he⟩ := three h4 jp
        have := hc' k l kl kp lp
        rw [hTd, hT, sum3 jk jl kl] at zs
        unfold M
        rw [he]
        linarith
      obtain ⟨j, k, jk, jp, kp, lt⟩ := this
      obtain ⟨x, xW, aff, hj, hk⟩ := viaPair z z0 j k jk jp kp lt
      have jT := (memT j).2 jp
      have kT := (memT k).2 kp
      have jk' : (⟨j, jT⟩ : T) ≠ ⟨k, kT⟩ := fun e => jk (Subtype.ext_iff.1 e)
      refine ⟨fun i => x i.1, (toW x xW.1).2 xW, {⟨j, jT⟩, ⟨k, kT⟩}, insert_nonempty _ _, ?_,
        fun i hi => ?_⟩
      · rw [wS _ (nu _ (by rw [card_pair jk']; omega)), map_insert, map_singleton, sum_pair jk']
        exact aff
      · rcases mem_insert.1 hi with e | e
        · rw [e, ← zT]; exact hj
        · rw [mem_singleton.1 e, ← zT]; exact hk
  have crit := criterion v T c h.single ⟨j0, hj0⟩ (fun _ _ => mp) (q_eq ▸ t0)
    (by rw [q_eq, vT]) (core w) (fun x hx => hx.1)
  rw [← set_eq, crit, and_iff_right Cstable]
  -- the condition of Theorem 6
  have dom_iff : ∀ z : N → ℝ, (∀ j, j ≠ p → 0 ≤ z j) → t v p < ∑ i ∈ T, z i →
      ∑ i ∈ T, z i ≤ v univ → 0 < m v p →
      ((∃ x ∈ core w, ∃ S ⊆ ({p} : Finset N), ∃ P : Finset T, (S.Nonempty ∨ P.Nonempty) ∧
        (∑ d ∈ S, c d) + ∑ i ∈ P, x i ≤ v (S ∪ P.map (Function.Embedding.subtype _)) ∧
        ∀ i ∈ P, z i.1 < x i) ↔ ¬ Bad v p z) := by
    intro z z0 zlo zhi mpos
    constructor
    · rintro ⟨x, xC, S, Sp, P, ne, aff, gain⟩ ⟨-, -, -, bpair, bH, btri⟩
      set y : N → ℝ := fun i => if hi : i ∈ T then x ⟨i, hi⟩ else m v p with hy
      have yT : ∀ i : T, y i.1 = x i := fun i => by simp only [hy, dif_pos i.2, Subtype.coe_eta]
      have yres : (fun i : T => y i.1) = x := funext yT
      have yp : y p = m v p := by simp [hy, hTd]
      have yW : y ∈ W v p := (toW y yp).1 (yres.symm ▸ xC)
      set R : Finset N := P.map (Function.Embedding.subtype _) with hR
      have RT : R ⊆ T := fun i hi => by
        obtain ⟨j, -, rfl⟩ := mem_map.1 hi; exact j.2
      have Rsum : ∑ i ∈ P, x i = ∑ i ∈ R, y i := by
        rw [hR, sum_map]; exact sum_congr rfl fun i _ => (yT i).symm
      have Rgain : ∀ i ∈ R, z i < y i := fun i hi => by
        obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
        exact (gain j hj).trans_eq (yT j).symm
      have Rc : R.card ≤ 3 := T3 ▸ card_le_card RT
      have R3 : R.card ≠ 3 := fun e => by
        have : R = T := eq_of_subset_of_card_le RT (by omega)
        have := sum_lt_sum_of_nonempty (card_pos.1 (by omega : 0 < R.card)) Rgain
        rw [‹R = T›, yW.2.1] at this
        linarith
      have gainp : ∀ i ∈ R, i ≠ p := fun i hi => (memT i).1 (RT hi)
      rcases (show S = ∅ ∨ S = {p} by
        rcases S.eq_empty_or_nonempty with a | a
        · exact Or.inl a
        · exact Or.inr ((subset_singleton_iff.1 Sp).resolve_left a.ne_empty)) with e | e
      · rw [e, sum_empty, zero_add, empty_union, Rsum] at aff
        have Rne : R.Nonempty := by
          rcases ne with a | a
          · exact absurd e a.ne_empty
          · exact a.map
        have := Rne.card_pos
        rcases (show R.card = 1 ∨ R.card = 2 by omega) with f | f
        · obtain ⟨i, hi⟩ := card_eq_one.1 f
          have iR : i ∈ R := hi ▸ mem_singleton_self i
          rw [hi, sum_singleton, h.single] at aff
          have := Rgain i iR
          linarith [z0 i (gainp i iR)]
        · obtain ⟨a, b, ab, hab⟩ := card_eq_two.1 f
          have aR : a ∈ R := by rw [hab]; simp
          have bR : b ∈ R := by rw [hab]; simp
          rw [hab, sum_pair ab] at aff
          have := bpair a b ab (gainp a aR) (gainp b bR)
          linarith [Rgain a aR, Rgain b bR]
      · have cp : ∑ d ∈ S, c d = m v p := by rw [e, sum_singleton]
        rw [e, Rsum, ← e, cp, e] at aff
        rcases (show R.card = 0 ∨ R.card = 1 ∨ R.card = 2 by omega) with f | f | f
        · rw [card_eq_zero.1 f, sum_empty, union_empty, h.single] at aff
          linarith
        · obtain ⟨j, hj⟩ := card_eq_one.1 f
          have jR : j ∈ R := hj ▸ mem_singleton_self j
          rw [hj, sum_singleton, show ({p} : Finset N) ∪ {j} = {p, j} from rfl] at aff
          have := bH j (gainp j jR)
          unfold H at this
          linarith [Rgain j jR]
        · obtain ⟨j, k, jk, hjk⟩ := card_eq_two.1 f
          have jR : j ∈ R := by rw [hjk]; simp
          have kR : k ∈ R := by rw [hjk]; simp
          have jp := gainp j jR
          have kp := gainp k kR
          obtain ⟨a, b, ja, jb, ab, ap, bp, hT, he⟩ := three h4 jp
          have : k ∈ (univ.erase p).erase j := mem_erase.2 ⟨jk.symm, (memT k).2 kp⟩
          rw [he, mem_insert, mem_singleton] at this
          obtain ⟨l, jl, kl, lp, hT'⟩ : ∃ l, j ≠ l ∧ k ≠ l ∧ l ≠ p ∧ univ.erase p = {j, k, l} := by
            rcases this with e | e
            · exact ⟨b, jb, e ▸ ab, bp, e ▸ hT⟩
            · refine ⟨a, ja, e ▸ ab.symm, ap, ?_⟩
              rw [hT, e, pair_comm]
          have U : ({p} : Finset N) ∪ {j, k} = univ.erase l := by
            refine eq_of_subset_of_card_le (fun i hi => mem_erase.2 ⟨?_, mem_univ _⟩) ?_
            · rcases mem_union.1 hi with a | a
              · rw [mem_singleton.1 a]; exact lp.symm
              · rcases mem_insert.1 a with a | a
                · rw [a]; exact jl
                · rw [mem_singleton.1 a]; exact kl
            · rw [card_erase_of_mem (mem_univ _), card_univ, h4,
                card_union_of_disjoint (by simp [jp.symm, kp.symm]), card_singleton, card_pair jk]
          rw [hjk, sum_pair jk, U] at aff
          have s := yW.2.1
          rw [hT', sum3 jk jl kl] at s
          have ml : m v l ≤ y l := by
            unfold m t at *
            linarith
          have Ml := (yW.2.2 l lp).2
          have Mj := (yW.2.2 j jp).2
          have Mk := (yW.2.2 k kp).2
          have gj := Rgain j jR
          have gk := Rgain k kR
          rcases btri j k l jk jl kl jp kp lp with a | a | a | a
          · linarith
          · linarith
          · linarith
          · linarith
    · intro nb
      have coreOf : ∀ x ∈ W v p, (fun i : T => x i.1) ∈ core w := fun x hx => (toW x hx.1).2 hx
      by_cases pairs : ∀ j k, j ≠ k → j ≠ p → k ≠ p → v {j, k} ≤ z j + z k
      swap
      · push Not at pairs
        obtain ⟨j, k, jk, jp, kp, lt⟩ := pairs
        obtain ⟨x, xW, aff, hj, hk⟩ := viaPair z z0 j k jk jp kp lt
        have jT := (memT j).2 jp
        have kT := (memT k).2 kp
        have jk' : (⟨j, jT⟩ : T) ≠ ⟨k, kT⟩ := fun e => jk (Subtype.ext_iff.1 e)
        refine ⟨_, coreOf x xW, ∅, empty_subset _, {⟨j, jT⟩, ⟨k, kT⟩}, Or.inr (insert_nonempty _ _),
          ?_, fun i hi => ?_⟩
        · rw [sum_empty, zero_add, empty_union, map_insert, map_singleton, sum_pair jk']
          exact aff
        · rcases mem_insert.1 hi with e | e
          · rw [e]; exact hj
          · rw [mem_singleton.1 e]; exact hk
      by_cases hH : ∀ j, j ≠ p → H v p j ≤ z j
      swap
      · push Not at hH
        obtain ⟨j, jp, lt⟩ := hH
        obtain ⟨k, l, jk, jl, kl, kp, lp, hT, he⟩ := three h4 jp
        have HM : H v p j ≤ t v p - v {k, l} := by
          have := h.compl j jp
          rw [he] at this
          unfold H m
          linarith
        have zj := z0 j jp
        have c1 := h.convex k j l jk.symm kl jl kp jp lp
        have c2 := h.convex l j k jl.symm kl.symm jk lp jp kp
        have c3 := h.convex j k l jk jl kl jp kp lp
        rw [pair_comm k j] at c1
        rw [pair_comm l j, pair_comm l k] at c2
        have n1 := h.nonneg j k jk jp kp
        have n2 := h.nonneg j l jl jp lp
        have n3 := h.nonneg k l kl kp lp
        -- a core point with `x j = H j`
        set a := H v p j with ha
        set b := min (t v p - a) (t v p - v {j, l}) with hb
        have a0 : 0 ≤ a := by linarith
        have b0 : 0 ≤ b := le_min (by linarith) (by unfold t; linarith)
        have b1 : b ≤ t v p - v {j, l} := min_le_right _ _
        have b2 : b ≤ t v p - a := min_le_left _ _
        have cc : t v p - a - b ≤ t v p - v {j, k} := by
          have : v {j, k} - a ≤ b := le_min (by unfold t; linarith) (by unfold t; linarith)
          linarith
        obtain ⟨x, xW, xj, -, -⟩ := core_point (v := v) (p := p) h4 jk jl kl hT a b
          (t v p - a - b) (by ring) a0 HM b0 b1 (by linarith) cc
        have jT := (memT j).2 jp
        refine ⟨_, coreOf x xW, {p}, Subset.rfl, {⟨j, jT⟩}, Or.inl (singleton_nonempty _), ?_,
          fun i hi => ?_⟩
        · rw [sum_singleton, sum_singleton, map_singleton,
            show ({p} : Finset N) ∪ {(Function.Embedding.subtype _) ⟨j, jT⟩} = {p, j} from rfl]
          show m v p + x j ≤ v {p, j}
          rw [xj, ha]; unfold H; linarith
        · rw [mem_singleton.1 hi]
          show z j < x j
          rw [xj]; exact lt
      have tri : ¬ ∀ j k l, j ≠ k → j ≠ l → k ≠ l → j ≠ p → k ≠ p → l ≠ p →
          M v p l < m v l ∨ M v p j ≤ z j ∨ M v p k ≤ z k ∨ t v p - m v l ≤ z j + z k :=
        fun c' => nb ⟨z0, zlo, zhi, pairs, hH, c'⟩
      push Not at tri
      obtain ⟨j, k, l, jk, jl, kl, jp, kp, lp, mM, zM, zM', zs⟩ := tri
      have hT : univ.erase p = {j, k, l} := by
        refine (eq_of_subset_of_card_le (fun i hi => ?_) ?_).symm
        · simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · exact (memT _).2 jp
          · exact (memT _).2 kp
          · exact (memT _).2 lp
        · rw [card_T h4, card_insert_of_notMem (by simp [jk, jl]), card_pair kl]
      have Mj : M v p j = t v p - v {k, l} := by
        unfold M; rw [hT, erase_insert (by simp [jk, jl])]
      have Mk : M v p k = t v p - v {j, l} := by
        unfold M; rw [hT, insert_comm, erase_insert (by simp [jk.symm, kl])]
      have Ml : M v p l = t v p - v {j, k} := by
        unfold M
        rw [hT, show ({j, k, l} : Finset N) = {l, j, k} by rw [pair_comm k l, insert_comm],
          erase_insert (by simp [jl.symm, kl.symm])]
      have ml0 : 0 ≤ m v l := sub_nonneg.2 (h.top l)
      have zj := z0 j jp
      have zk := z0 k kp
      have pjk := pairs j k jk jp kp
      set g := min (min (M v p j - z j) (M v p k - z k)) ((t v p - m v l - (z j + z k)) / 2) with hg
      have g0 : 0 < g := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      have g1 : g ≤ M v p j - z j := le_trans (min_le_left _ _) (min_le_left _ _)
      have g2 : g ≤ M v p k - z k := le_trans (min_le_left _ _) (min_le_right _ _)
      have g3 : g ≤ (t v p - m v l - (z j + z k)) / 2 := min_le_right _ _
      obtain ⟨x, xW, xj, xk, xl⟩ := core_point (v := v) (p := p) h4 jk jl kl hT (z j + g)
        (z k + g) (t v p - (z j + g) - (z k + g)) (by ring) (by linarith) (by rw [← Mj]; linarith)
        (by linarith) (by rw [← Mk]; linarith) (by linarith) (by linarith)
      have jT := (memT j).2 jp
      have kT := (memT k).2 kp
      have jk' : (⟨j, jT⟩ : T) ≠ ⟨k, kT⟩ := fun e => jk (Subtype.ext_iff.1 e)
      refine ⟨_, coreOf x xW, {p}, Subset.rfl, {⟨j, jT⟩, ⟨k, kT⟩},
        Or.inl (singleton_nonempty _), ?_, fun i hi => ?_⟩
      · have U : ({p} : Finset N) ∪ {j, k} = univ.erase l := by
          refine eq_of_subset_of_card_le (fun i hi => mem_erase.2 ⟨?_, mem_univ _⟩) ?_
          · rcases mem_union.1 hi with a | a
            · rw [mem_singleton.1 a]; exact lp.symm
            · rcases mem_insert.1 a with a | a
              · rw [a]; exact jl
              · rw [mem_singleton.1 a]; exact kl
          · rw [card_erase_of_mem (mem_univ _), card_univ, h4,
              card_union_of_disjoint (by simp [jp.symm, kp.symm]), card_singleton, card_pair jk]
        rw [sum_singleton, sum_pair jk', map_insert, map_singleton]
        simp only [Function.Embedding.subtype_apply]
        rw [U]
        show m v p + (x j + x k) ≤ v (univ.erase l)
        rw [xj, xk]
        have h1 : m v p = v univ - t v p := rfl
        have h2 : m v l = v univ - v (univ.erase l) := rfl
        linarith
      · rcases mem_insert.1 hi with e | e
        · rw [e]; show z j < x j; rw [xj]; linarith
        · rw [mem_singleton.1 e]; show z k < x k; rw [xk]; linarith
  -- assemble
  have qc : q v T c = t v p := q_eq
  constructor
  · intro hcond
    rcases mp.eq_or_lt with e | mpos
    · exact Or.inl e.symm
    refine Or.inr fun ⟨z, hz⟩ => ?_
    obtain ⟨z0, zlo, zhi, -⟩ := id hz
    have := hcond {p} (singleton_nonempty p) (by rw [Tc]) (fun d hd => by
      simpa [hc] using mpos) (fun i => z i.1) (fun i => z0 _ ((memT _).1 i.2))
      (by rw [qc, sumT]; exact zlo) (by
        rw [qc, sumT, sum_singleton]
        have h1 : c p = v univ - t v p := rfl
        linarith)
    exact (dom_iff z z0 zlo zhi mpos).1 this hz
  · rintro (e | nb) U Une UT cU z z0 zlo zhi
    · obtain ⟨d, hd⟩ := Une
      have : 0 < m v p := cU d hd
      linarith
    have Up : U = {p} := by
      rw [Tc] at UT
      exact (subset_singleton_iff.1 UT).resolve_left Une.ne_empty
    have mpos : 0 < m v p := cU p (by rw [Up]; simp)
    set y : N → ℝ := fun i => if hi : i ∈ T then z ⟨i, hi⟩ else 0 with hy
    have yT : ∀ i : T, y i.1 = z i := fun i => by simp only [hy, dif_pos i.2, Subtype.coe_eta]
    have ys : ∑ i ∈ T, y i = ∑ i, z i := by
      rw [← sumT]; exact sum_congr rfl fun i _ => yT i
    rw [qc] at zlo zhi
    rw [Up, sum_singleton] at zhi
    have h1 : c p = v univ - t v p := rfl
    have := (dom_iff y (fun j jp => by
      rw [show y j = z ⟨j, (memT j).2 jp⟩ from yT ⟨j, (memT j).2 jp⟩]; exact z0 _)
      (ys ▸ zlo) (by rw [ys]; linarith) mpos).2 (fun hb => nb ⟨y, hb⟩)
    rw [Up]
    obtain ⟨x, xC, S, SU, P, ne, aff, gain⟩ := this
    exact ⟨x, xC, S, SU, P, ne, aff, fun i hi => (yT i) ▸ gain i hi⟩

end VNM.Four

#print axioms VNM.Four.theoremC
