import ZeroPayment
import LargeNear

/-!
EXISTENCE-v43, Appendix F: Theorem Z joined with Theorem D.

* `zeroD`: `v` zero-normalised superadditive, `Q` four players with `v {k,l} + v (Q - k) ≤ v N` for
  distinct `k, l ∈ Q`, and either `Core (v|Q at total v N) = ∅` or `v N ≤ v Q` ⇒ `v` is solvable.
* `near`: near-equal six-player games with four players whose four triples are all strong (`HasQ`),
  `a + 2 ε ≤ b < 1/4 - ε`.  No condition on `a`.
* `quadruples`: 596 of the 1024 strong/weak systems have such four players.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset
open scoped Classical

namespace VNM.ZeroD

open VNM.Product VNM.ZeroPayment VNM.NearEqualAll VNM.LargeNear VNM.Joining

section General

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (Q : Finset N)

/-- **Theorem Z with Theorem D.** -/
theorem zeroD (h0 : ∀ i, v {i} = 0) (v0 : v ∅ = 0) (sa : Superadditive v) (four : Q.card = 4)
    (ha : ∀ k ∈ Q, ∀ l ∈ Q, k ≠ l → v {k, l} + v (Q.erase k) ≤ v univ)
    (hc : core (w v Q) = ∅ ∨ v univ ≤ v Q) : Solvable v := by
  have cardQ : Fintype.card Q = 4 := by rw [Fintype.card_coe]; exact four
  have pos : ∀ S : Finset N, 0 ≤ v S := by
    intro S
    induction S using Finset.induction with
    | empty => exact v0.ge
    | insert i S hi ih =>
      have := sa {i} S (by simpa using hi)
      rw [h0, ← insert_eq] at this
      linarith
  have nu : ∀ P : Finset Q, P.card < 4 → P ≠ univ := fun P hP c => by
    rw [c, card_univ, cardQ] at hP; omega
  have img1 : ∀ i : Q, w v Q {i} = 0 := fun i => by
    rw [w_proper v Q (nu _ (by simp)), map_singleton]
    exact h0 _
  have img2 : ∀ i j : Q, w v Q {i, j} = v {i.1, j.1} := fun i j => by
    rw [w_proper v Q (nu _ (card_le_two.trans_lt (by decide))), map_insert, map_singleton]
    rfl
  have img3 : ∀ r : Q, w v Q (univ.erase r) = v (Q.erase r.1) := fun r => by
    rw [w_proper v Q (nu _ (by rw [card_erase_of_mem (mem_univ _), card_univ, cardQ]; decide)),
      VNM.Large.erase_map]
  have D : VNM.FourD.Hyp (w v Q) := by
    refine ⟨img1, fun i j _ => ?_, fun i j r ij ri rj => ?_, fun i j ij => ?_⟩
    · rw [img2]; exact pos _
    · rw [img2, img3]
      have s : ({i.1, j.1} : Finset N) ⊆ Q.erase r.1 := by
        intro t ht
        rcases mem_insert.1 ht with e | ht
        · rw [e]; exact mem_erase.2 ⟨fun c => ri (Subtype.ext c.symm), i.2⟩
        · rw [mem_singleton.1 ht]; exact mem_erase.2 ⟨fun c => rj (Subtype.ext c.symm), j.2⟩
      have := sa {i.1, j.1} (Q.erase r.1 \ {i.1, j.1}) disjoint_sdiff
      rw [union_sdiff_of_subset s] at this
      linarith [pos (Q.erase r.1 \ {i.1, j.1})]
    · unfold VNM.FourD.m
      rw [img2, img3, w_univ]
      have := ha i.1 i.2 j.1 j.2 fun c => ij (Subtype.ext c)
      linarith
  obtain ⟨W, hW⟩ : Solvable (w v Q) := four_solvable _ cardQ (Or.inl D)
  have ne : Q.Nonempty := card_pos.1 (by omega)
  rcases hc with hc | hc
  · exact ⟨_, zero_payment v Q h0 v0 ne hc W hW⟩
  · have q0 : q v Q (fun _ => 0) = v univ := by
      unfold q; rw [sum_const_zero, sub_zero]
    refine ⟨_, (criterion v Q (fun _ => 0) h0 ne (fun _ _ => le_rfl) (by rw [q0]; exact pos _)
      (by rw [q0]; exact hc) W hW.1).2 ⟨hW, ?_⟩⟩
    intro U hU _ pos' z _ _ _
    obtain ⟨d, hd⟩ := hU
    exact absurd (pos' d hd) (lt_irrefl _)

end General

/-! ## Near-equal games -/

/-- Four players whose four triples are all strong. -/
def HasQ (v : Finset (Fin 6) → ℝ) : Prop :=
  ∃ Q : Finset (Fin 6), Q.card = 4 ∧ ∀ k ∈ Q, St v (Q.erase k)

/-- The same on a system `m` of the finite table. -/
def hasQ (m : ℕ) : Bool :=
  (List.finRange 6).any fun d => (List.finRange 6).any fun e => decide (d < e) &&
    (List.finRange 6).all fun k => k == d || k == e ||
      bit m (∑ i ∈ ((univ.erase d).erase e).erase k, 2 ^ (i : ℕ))

set_option maxRecDepth 100000 in
/-- 596 systems have such four players. -/
lemma quadruples : ((List.range 1024).filter hasQ).length = 596 := by decide

variable {v : Finset (Fin 6) → ℝ} {a b ε : ℝ}

/-- **The corollary.** -/
theorem near (h : Near v a b ε) (b1 : a + 2 * ε ≤ b) (b2 : b < 1 / 4 - ε) (hQ : HasQ v) :
    Solvable v := by
  obtain ⟨Q, four, strong⟩ := hQ
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h.pairs {0, 1} (by decide))
  have v0 : v ∅ = 0 := by
    have c := h.cs ∅
    rw [compl_empty] at c
    linarith
  have c3 : ∀ k ∈ Q, (Q.erase k).card = 3 := fun k hk => by rw [card_erase_of_mem hk, four]
  -- every strong triple is near `1 - b`
  have near1 : ∀ k ∈ Q, 1 - b - ε ≤ v (Q.erase k) ∧ v (Q.erase k) ≤ 1 - b + ε := by
    intro k hk
    have half : 1 / 2 ≤ v (Q.erase k) := by
      rcases strong k hk with s | s
      exacts [s.le, s.1.ge]
    rcases h.triples _ (c3 k hk) with t | t <;> have := abs_le.1 t
    · exact absurd this.2 (not_le.2 (by linarith))
    · constructor <;> linarith [this.1, this.2]
  refine zeroD v Q h.zero v0 h.sa four (fun k hk l _ kl => ?_) (Or.inl ?_)
  · have p := abs_le.1 (h.pairs {k, l} (card_pair kl))
    rw [h.one]
    linarith [p.2, (near1 k hk).2]
  -- the core is empty
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have cardQ : Fintype.card Q = 4 := by rw [Fintype.card_coe]; exact four
  have le : ∀ r : Q, 1 - b - ε ≤ ∑ i ∈ univ.erase r, x i := fun r => by
    have h1 := hx.2 (univ.erase r)
    have ne : (univ : Finset Q).erase r ≠ univ := fun c => by
      have := mem_univ r
      rw [← c] at this
      exact (mem_erase.1 this).1 rfl
    rw [w_proper v Q ne, VNM.Large.erase_map] at h1
    exact (near1 r.1 r.2).1.trans h1
  have tot : ∑ i, x i = 1 := by
    rw [hx.1.1, w_univ, h.one]
  have sum : ∑ r : Q, ∑ i ∈ univ.erase r, x i = 3 := by
    have e : ∀ r : Q, ∑ i ∈ univ.erase r, x i = 1 - x r := fun r => by
      rw [← tot, ← sum_erase_add univ x (mem_univ r)]; ring
    simp only [e]
    rw [sum_sub_distrib, sum_const, card_univ, cardQ, tot]
    norm_num
  have := sum_le_sum (s := (univ : Finset Q)) fun r _ => le r
  rw [sum, sum_const, card_univ, cardQ, nsmul_eq_mul] at this
  push_cast at this
  linarith

/-! ## A member -/

/-- Strong iff three of the players `2,3,4,5`, or two of them and player `0`. -/
def tw (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then 1
  else if S.card = 3 then
    (if 0 ∉ S ∧ 1 ∉ S then 17 else if 0 ∈ S ∧ 1 ∉ S then 17 else 3)
  else if S.card = 4 then 19
  else 20

noncomputable def member : Finset (Fin 6) → ℝ := fun S => (tw S : ℝ) / 20

set_option maxRecDepth 100000 in
lemma tw_add : ∀ S U : Finset (Fin 6), Disjoint S U → tw S + tw U ≤ tw (S ∪ U) := by decide

set_option maxRecDepth 100000 in
lemma tw_compl : ∀ S : Finset (Fin 6), tw S + tw Sᶜ = tw univ := by decide

/-- `a = 1/20`, `b = 3/20 = 3 a`: between `3a/2` and `4a`. -/
lemma member_near : Near member (1 / 20) (3 / 20) 0 := by
  have val : ∀ (S : Finset (Fin 6)) (n : ℕ), tw S = n → member S = n / 20 :=
    fun S n h => by unfold member; rw [h]
  refine ⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩
  · rw [val _ 0 (by unfold tw; rw [if_pos (by rw [card_singleton])])]; norm_num
  · unfold member
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tw_add S U dis) (by norm_num)
  · unfold member
    rw [← add_div]
    congr 1
    exact_mod_cast tw_compl S
  · rw [val univ 20 (by decide)]; norm_num
  · rw [val S 1 (by unfold tw; rw [k]; rfl)]; norm_num
  · have : tw S = 17 ∨ tw S = 3 := by
      unfold tw
      rw [k]
      simp only [show ¬ (3 : ℕ) ≤ 1 by decide, show (3 : ℕ) ≠ 2 by decide, if_false, if_true]
      split_ifs <;> simp
    rcases this with e | e
    · rw [val S 17 e]; right; norm_num
    · rw [val S 3 e]; left; norm_num

lemma member_hasQ : HasQ member := by
  refine ⟨{2, 3, 4, 5}, by decide, fun k hk => Or.inl ?_⟩
  have : ∀ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
      tw (({2, 3, 4, 5} : Finset (Fin 6)).erase k) = 17 := by decide
  unfold member
  rw [this k hk]; norm_num

theorem member_solvable : Solvable member :=
  near member_near (by norm_num) (by norm_num) member_hasQ

end VNM.ZeroD

#print axioms VNM.ZeroD.zeroD
#print axioms VNM.ZeroD.near
#print axioms VNM.ZeroD.quadruples
#print axioms VNM.ZeroD.member_solvable
