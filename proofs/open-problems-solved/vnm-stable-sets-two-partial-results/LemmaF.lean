import CoreAlone
import TheoremD

/-!
EXISTENCE-v41, App. D s. 16.3, Lemma F in the corrected form (with `p + 2β < 1/3`). `d` is paid
`p = v{d,e}`, `e` nothing, the four others (`T`) divide by the core of the game on `T`.
`A` bounds the pairs of `T`, `B` its triples, `α` the `v{e,t}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.LemmaF

open VNM.Product

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N)

/-- The hypotheses of the lemma. -/
structure Hyp (d e : N) (A B α β : ℝ) : Prop where
  zero : ∀ i, v {i} = 0
  empty : v ∅ = 0
  sa : Superadditive v
  one : v univ = 1
  de : d ≠ e
  compl : Tᶜ = {d, e}
  four : T.card = 4
  /-- constant sum, for the coalitions needed -/
  cs : v T = 1 - v {d, e}
  cst : ∀ t ∈ T, v (insert d (T.erase t)) = 1 - v {e, t}
  pairs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → v {i, j} ≤ A
  triples : ∀ t ∈ T, v (T.erase t) ≤ B
  alpha : ∀ t ∈ T, v {e, t} ≤ α
  βA : A / 2 ≤ β
  βB : B / 3 ≤ β
  c1 : v {d, e} + α < 1 / 4
  c2 : v {d, e} + α + β < 1 / 3
  c3 : v {d, e} + β < 1 / 4
  c4 : v {d, e} + 2 * β < 1 / 3
  c5 : A + B + v {d, e} ≤ 1
  c6 : 2 * B + v {d, e} ≤ 1
  c7 : 3 * A + v {d, e} ≤ 1

/-- The payments outside `T`. -/
noncomputable def cc (d e : N) : N → ℝ := fun i => if i = d then v {d, e} else 0

/-- The game on `T`. -/
noncomputable abbrev w (d e : N) : Finset T → ℝ := sub v T (cc v d e)

variable {v T} {d e : N} {A B α β : ℝ}

namespace Hyp

variable (H : Hyp v T d e A B α β)
include H

lemma nn (S : Finset N) (ne : S.Nonempty) : 0 ≤ v S := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => rw [H.zero]
  | cons i S hi ne ih =>
    have := H.sa S {i} (disjoint_singleton_right.2 hi)
    rw [H.zero, add_zero, union_comm, ← insert_eq] at this
    rw [cons_eq_insert]
    exact ih.trans this

lemma mono (S U : Finset N) (ne : S.Nonempty) (h : S ⊆ U) : v S ≤ v U := by
  by_cases k : (U \ S).Nonempty
  · have := H.sa S (U \ S) disjoint_sdiff
    rw [union_sdiff_of_subset h] at this
    linarith [H.nn _ k]
  · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at k
    rw [h.antisymm k]

lemma v0 : v ∅ ≤ 0 := by
  have := H.sa ∅ ∅ (disjoint_empty_left _)
  rw [union_empty] at this
  linarith

lemma p0 : 0 ≤ v {d, e} := H.nn _ (insert_nonempty _ _)

lemma card : Fintype.card T = 4 := by rw [Fintype.card_coe, H.four]

lemma qv : q v T (cc v d e) = 1 - v {d, e} := by
  unfold q cc
  rw [H.one, H.compl, sum_pair H.de, if_pos rfl, if_neg H.de.symm, add_zero]

lemma w_univ : w v T d e univ = 1 - v {d, e} := by
  have : w v T d e univ = q v T (cc v d e) := if_pos rfl
  rw [this, H.qv]

lemma w_proper {P : Finset T} (hP : P ≠ univ) :
    w v T d e P = v (P.map (Function.Embedding.subtype _)) := if_neg hP

lemma ne_univ {P : Finset T} (h : P.card < 4) : P ≠ univ := fun k => by
  rw [k, card_univ, H.card] at h
  exact lt_irrefl _ h

lemma w_single (i : T) : w v T d e {i} = 0 := by
  rw [H.w_proper (H.ne_univ (by rw [card_singleton]; norm_num)), map_singleton, H.zero]

lemma w_pair (i j : T) (ij : i ≠ j) : w v T d e {i, j} = v {i.1, j.1} := by
  rw [H.w_proper (H.ne_univ (by rw [card_pair ij]; norm_num)), map_insert, map_singleton]
  rfl

lemma w_erase (i : T) : w v T d e (univ.erase i) = v (T.erase i.1) := by
  rw [H.w_proper (H.ne_univ (by
    rw [card_erase_of_mem (mem_univ i), card_univ, H.card]; norm_num)), map_erase]
  congr 2
  ext x
  simp

lemma pair_le (i j : T) (ij : i ≠ j) : w v T d e {i, j} ≤ A := by
  rw [H.w_pair i j ij]
  exact H.pairs _ i.2 _ j.2 (fun k => ij (Subtype.ext k))

lemma A0 : 0 ≤ A := by
  obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.1 (by rw [H.four]; norm_num : 1 < T.card)
  exact (H.nn _ (insert_nonempty _ _)).trans (H.pairs i hi j hj ij)

lemma B0 : 0 ≤ B := by
  obtain ⟨t, ht⟩ : T.Nonempty := card_pos.1 (by rw [H.four]; norm_num)
  refine (H.nn _ (card_pos.1 ?_)).trans (H.triples t ht)
  rw [card_erase_of_mem ht, H.four]
  norm_num

/-- **The core of the game on `T` is stable.** -/
theorem core_stable : IsStable (w v T d e) (core (w v T d e)) := by
  set u := w v T d e with hu
  have card := H.card
  have p00 : 0 ≤ v {d, e} := H.p0
  have A00 := H.A0
  have B00 := H.B0
  have c5 := H.c5
  have c6 := H.c6
  have c7 := H.c7
  have uu : u univ = 1 - v {d, e} := H.w_univ
  have mo : ∀ i : T, 1 - v {d, e} - B ≤ FourD.m u i := fun i => by
    have := H.triples _ i.2
    unfold FourD.m
    rw [uu, hu, H.w_erase]
    linarith
  have nonneg : ∀ i j : T, i ≠ j → 0 ≤ u {i, j} := fun i j ij => by
    rw [hu, H.w_pair i j ij]; exact H.nn _ (insert_nonempty _ _)
  have mono : ∀ i j r : T, i ≠ j → r ≠ i → r ≠ j → u {i, j} ≤ u (univ.erase r) := by
    intro i j r ij ri rj
    rw [hu, H.w_pair i j ij, H.w_erase]
    refine H.mono _ _ (insert_nonempty _ _) fun x hx => ?_
    rcases mem_insert.1 hx with k | hx
    · rw [k]; exact mem_erase.2 ⟨fun k => ri (Subtype.ext k.symm), i.2⟩
    · rw [mem_singleton.1 hx]
      exact mem_erase.2 ⟨fun k => rj (Subtype.ext k.symm), j.2⟩
  have le : ∀ i j : T, i ≠ j → u {i, j} ≤ A := fun i j ij => H.pair_le i j ij
  have hyp : FourD.Hyp u := by
    refine ⟨fun i => by rw [hu]; exact H.w_single i, nonneg, mono, fun i j ij => ?_⟩
    linarith [le i j ij, mo i]
  refine FourD.core_stable card hyp ?_ ?_ (fun k => ?_) (fun i j k l _ _ _ _ _ kl => ?_)
  · have e0 : (∅ : Finset T) ≠ univ := H.ne_univ (by rw [card_empty]; norm_num)
    rw [hu, H.w_proper e0, map_empty, H.empty]
  · have := sum_le_sum (s := (univ : Finset T)) (fun i _ => mo i)
    rw [sum_const, card_univ, card, nsmul_eq_mul] at this
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at this
    linarith
  · have := sum_le_card_nsmul (univ.erase k) (fun j => u {j, k}) A fun j hj =>
      le j k (mem_erase.1 hj).1
    rw [card_erase_of_mem (mem_univ _), card_univ, card, nsmul_eq_mul,
      show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num] at this
    unfold FourD.f
    linarith
  · linarith [mo i, mo j, nonneg k l kl]

/-- **A core point beats every underpaid `z`** through `d` and three players of `T`. -/
theorem dom (z : T → ℝ) (z0 : ∀ i, 0 ≤ z i) (zle : ∑ i, z i ≤ 1) :
    ∃ x ∈ core (w v T d e), ∃ t : T, (∀ i, i ≠ t → z i < x i) ∧
      ∑ i ∈ univ.erase t, x i + v {d, e} ≤ 1 - v {e, t.1} := by
  have card := H.card
  obtain ⟨t, -, tmax⟩ := exists_max_image univ z (card_pos.1 (by rw [card_univ, card]; norm_num))
  have card3 : (univ.erase t).card = 3 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, card]
  obtain ⟨a, b, c, ab, ac, bc, e3⟩ := card_eq_three.1 card3
  have mem3 : ∀ i ∈ ({a, b, c} : Finset T), i ≠ t := fun i hi => (mem_erase.1 (e3 ▸ hi)).1
  have at' : a ≠ t := mem3 a (by simp)
  have bt : b ≠ t := mem3 b (by simp)
  have ct : c ≠ t := mem3 c (by simp)
  have sum3 : ∀ x : T → ℝ, ∑ i ∈ univ.erase t, x i = x a + x b + x c := fun x => by
    rw [e3, sum_insert (by simp [ab, ac]), sum_pair bc]; ring
  have sum4 : ∀ x : T → ℝ, ∑ i, x i = x t + (x a + x b + x c) := fun x => by
    rw [← add_sum_erase univ x (mem_univ t), sum3]
  have mem4 : ∀ i : T, i = t ∨ i = a ∨ i = b ∨ i = c := fun i => by
    by_cases k : i = t
    · exact Or.inl k
    · have : i ∈ univ.erase t := mem_erase.2 ⟨k, mem_univ _⟩
      rw [e3] at this
      exact Or.inr (by simpa only [mem_insert, mem_singleton] using this)
  set p := v {d, e} with hp
  have p00 : 0 ≤ p := H.p0
  have α0 : 0 ≤ α := (H.nn _ (insert_nonempty _ _)).trans (H.alpha _ t.2)
  have A00 := H.A0
  have β00 : 0 ≤ β := by linarith [H.βA]
  have βA := H.βA
  have βB := H.βB
  have c1 := H.c1
  have c2 := H.c2
  have c3 := H.c3
  have c4 := H.c4
  have za := tmax a (mem_univ _)
  have zb := tmax b (mem_univ _)
  have zc := tmax c (mem_univ _)
  have za0 := z0 a
  have zb0 := z0 b
  have zc0 := z0 c
  have zt : z t + (z a + z b + z c) ≤ 1 := by rwa [← sum4]
  set M := max (z a) β + max (z b) β + max (z c) β with hM
  have Mb : M + α < 1 - p ∧ M + β < 1 - p := by
    rw [hM]
    rcases max_cases (z a) β with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
      rcases max_cases (z b) β with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
      rcases max_cases (z c) β with ⟨e4, h4⟩ | ⟨e4, h4⟩ <;> rw [e1, e2, e4] <;>
      constructor <;> linarith
  set δ := (1 - p - M - max α β) / 4 with hδ
  have mx : M + max α β < 1 - p := by
    have := max_lt (show α < 1 - p - M by linarith [Mb.1])
      (show β < 1 - p - M by linarith [Mb.2])
    linarith
  have δ0 : 0 < δ := by linarith
  set xa := max (z a + δ) β with hxa
  set xb := max (z b + δ) β with hxb
  set xc := max (z c + δ) β with hxc
  set xt := 1 - p - xa - xb - xc with hxt
  have up : ∀ s : ℝ, max (s + δ) β ≤ max s β + δ := fun s =>
    max_le (by linarith [le_max_left s β]) (by linarith [le_max_right s β])
  have xtM : max α β ≤ xt := by
    have := up (z a)
    have := up (z b)
    have := up (z c)
    linarith
  have xtα : α ≤ xt := (le_max_left _ _).trans xtM
  have xtβ : β ≤ xt := (le_max_right _ _).trans xtM
  have xaβ : β ≤ xa := le_max_right _ _
  have xbβ : β ≤ xb := le_max_right _ _
  have xcβ : β ≤ xc := le_max_right _ _
  set x : T → ℝ := fun i => if i = t then xt else if i = a then xa else if i = b then xb else xc
    with hx
  have et : x t = xt := if_pos rfl
  have ea : x a = xa := by simp only [hx, if_neg at', if_true]
  have eb : x b = xb := by simp only [hx, if_neg bt, if_neg ab.symm, if_true]
  have ec : x c = xc := by simp only [hx, if_neg ct, if_neg ac.symm, if_neg bc.symm]
  have tot : ∑ i, x i = 1 - p := by rw [sum4, et, ea, eb, ec]; linarith
  have geβ : ∀ i, β ≤ x i := fun i => by
    rcases mem4 i with k | k | k | k <;> rw [k]
    · rw [et]; exact xtβ
    · rw [ea]; exact xaβ
    · rw [eb]; exact xbβ
    · rw [ec]; exact xcβ
  have nonneg : ∀ i, 0 ≤ x i := fun i => β00.trans (geβ i)
  have inImp : x ∈ imputations (w v T d e) :=
    ⟨tot.trans H.w_univ.symm, fun i => by rw [H.w_single]; exact nonneg i⟩
  have inCore : x ∈ core (w v T d e) := by
    refine ⟨inImp, fun P => ?_⟩
    have le4 : P.card ≤ 4 := card ▸ card_le_univ P
    have k : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 ∨ P.card = 4 := by omega
    rcases k with k | k | k | k | k
    · rw [card_eq_zero] at k
      subst k
      rw [sum_empty, H.w_proper (H.ne_univ (by rw [card_empty]; norm_num)), map_empty]
      exact H.v0
    · obtain ⟨i, rfl⟩ := card_eq_one.1 k
      rw [H.w_single, sum_singleton]
      exact nonneg i
    · obtain ⟨i, j, ij, rfl⟩ := card_eq_two.1 k
      rw [sum_pair ij]
      refine (H.pair_le i j ij).trans ?_
      linarith [geβ i, geβ j]
    · obtain ⟨i, j, l, ij, il, jl, rfl⟩ := card_eq_three.1 k
      rw [sum_insert (by simp [ij, il]), sum_pair jl]
      have c1' : (({i, j, l} : Finset T)ᶜ).card = 1 := by rw [card_compl, card, k]
      obtain ⟨m, hm⟩ := card_eq_one.1 c1'
      have eP : ({i, j, l} : Finset T) = univ.erase m := by
        rw [← compl_compl ({i, j, l} : Finset T), hm, compl_singleton]
      rw [eP, H.w_erase]
      refine (H.triples _ m.2).trans ?_
      linarith [geβ i, geβ j, geβ l]
    · have : P = univ := eq_univ_of_card P (k.trans card.symm)
      rw [this, H.w_univ, tot]
  refine ⟨x, inCore, t, fun i it => ?_, ?_⟩
  · rcases mem4 i with k | k | k | k
    · exact absurd k it
    · rw [k, ea]; linarith [le_max_left (z a + δ) β]
    · rw [k, eb]; linarith [le_max_left (z b + δ) β]
    · rw [k, ec]; linarith [le_max_left (z c + δ) β]
  · rw [sum3, ea, eb, ec]
    linarith [H.alpha _ t.2]

/-- **Lemma F**: `{x_d = p, x_e = 0} × Core(w)` is stable. -/
theorem stable : IsStable v (lifted T (cc v d e) (core (w v T d e))) := by
  have p00 : 0 ≤ v {d, e} := H.p0
  have qv := H.qv
  have Tne : T.Nonempty := card_pos.1 (by rw [H.four]; norm_num)
  have dT : d ∉ T := by rw [← mem_compl, H.compl]; exact mem_insert_self _ _
  have eT : e ∉ T := by
    rw [← mem_compl, H.compl]; exact mem_insert_of_mem (mem_singleton_self _)
  have ccd : cc v d e d = v {d, e} := if_pos rfl
  have cce : cc v d e e = 0 := if_neg H.de.symm
  refine CoreAlone.core_alone_strict v T (cc v d e) H.zero Tne (fun i _ => ?_)
    (by rw [qv, ← H.cs]; exact H.nn _ Tne) (by rw [qv, H.cs]) ?_ _ H.core_stable
  · unfold cc; split_ifs
    exacts [p00, le_rfl]
  intro y hy une zq _
  have y0 : ∀ i, 0 ≤ y i := fun i => by have := hy.2 i; rwa [H.zero] at this
  have yd : y d < v {d, e} := by
    obtain ⟨i, hi⟩ := une
    rw [CoreAlone.under, mem_filter, H.compl, mem_insert, mem_singleton] at hi
    obtain ⟨rfl | rfl, lt⟩ := hi
    · rwa [ccd] at lt
    · rw [cce] at lt
      exact absurd lt (not_lt.2 (y0 _))
  have tot : (∑ i : T, y i.1) + (y d + y e) = 1 := by
    rw [← H.one, ← hy.1, ← sum_add_sum_compl T y, sum_coe_sort T y, H.compl, sum_pair H.de]
  obtain ⟨x, xC, t, lt, le⟩ := H.dom (fun i => y i.1) (fun i => y0 _)
    (by linarith [y0 d, y0 e])
  refine ⟨x, xC, ?_⟩
  set X := CoreAlone.point T (cc v d e) x with hX
  have XT : ∀ i : T, X i.1 = x i := fun i => by
    rw [hX]; unfold CoreAlone.point; simp only [dif_pos i.2, Subtype.coe_eta]
  have Xd : X d = v {d, e} := by
    rw [hX]; unfold CoreAlone.point; rw [dif_neg dT, ccd]
  set P : Finset N := (univ.erase t).map (Function.Embedding.subtype _) with hP
  have eP : P = T.erase t.1 := by
    rw [hP, map_erase]
    congr 1
    ext i
    simp
  have dP : d ∉ T.erase t.1 := fun h => dT (mem_of_mem_erase h)
  refine ⟨insert d (T.erase t.1), insert_nonempty _ _, ?_, fun i hi => ?_⟩
  · have s : ∑ i ∈ T.erase t.1, X i = ∑ i ∈ univ.erase t, x i := by
      rw [← eP, hP, sum_map]
      exact sum_congr rfl fun i _ => XT i
    rw [sum_insert dP, Xd, s, H.cst _ t.2]; linarith
  · rcases mem_insert.1 hi with k | hi
    · rw [k, Xd]; exact yd
    obtain ⟨it, iT⟩ := mem_erase.1 hi
    have := lt ⟨i, iT⟩ (fun k => it (congrArg Subtype.val k))
    rw [show X i = x ⟨i, iT⟩ from XT ⟨i, iT⟩]
    exact this

theorem solvable : Solvable v := ⟨_, H.stable⟩

end Hyp

end VNM.LemmaF

#print axioms VNM.LemmaF.Hyp.core_stable
#print axioms VNM.LemmaF.Hyp.stable
#print axioms VNM.LemmaF.Hyp.solvable
