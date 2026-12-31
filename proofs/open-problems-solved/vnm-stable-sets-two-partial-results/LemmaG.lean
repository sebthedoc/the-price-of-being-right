import CoreAlone
import TheoremD
import TheoremG4

/-!
EXISTENCE-v41, App. D s. 16.4, Lemma G. `d` is paid `p = v{d,e}`, `e` nothing, the four others
(`T`, total `q = v T = 1 - p`) divide by a stable set of the game on `T`. `s` is one player of `T`,
`P0 = T - s`, `S = v P0`, `h = q - S`, `A` bounds the pairs of `T`, `B` the other triples.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.LemmaG

open VNM.Product

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N)

/-- The hypotheses of the lemma. -/
structure Hyp (d e s : N) (A B : ℝ) : Prop where
  zero : ∀ i, v {i} = 0
  sa : Superadditive v
  one : v univ = 1
  de : d ≠ e
  compl : Tᶜ = {d, e}
  four : T.card = 4
  mem : s ∈ T
  /-- constant sum, for the one coalition needed -/
  cs : v T = 1 - v {d, e}
  pairs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → v {i, j} ≤ A
  weak : ∀ x ∈ T, x ≠ s → v (T.erase x) ≤ B
  A6 : A < 1 / 6
  Bh : (B - (1 - v {d, e} - v (T.erase s))) / 2 < 1 / 6
  big : 2 / 3 + max A B < v (T.erase s)
  dxy : ∀ x ∈ T, ∀ y ∈ T, x ≠ s → y ≠ s → x ≠ y → 2 / 3 < v {d, x, y} - v {d, e}

/-- The payments outside `T`. -/
noncomputable def cc (d e : N) : N → ℝ := fun i => if i = d then v {d, e} else 0

/-- The game on `T`. -/
noncomputable abbrev w (d e : N) : Finset T → ℝ := sub v T (cc v d e)

variable {v T} {d e s : N} {A B : ℝ}

namespace Hyp

variable (H : Hyp v T d e s A B)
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

/-- `h ≥ 0`. -/
lemma h0 : v (T.erase s) ≤ 1 - v {d, e} := by
  rw [← H.cs]
  refine H.mono _ _ (card_pos.1 ?_) (erase_subset _ _)
  rw [card_erase_of_mem H.mem, H.four]
  norm_num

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
  obtain ⟨i, hi⟩ : (T.erase s).Nonempty := card_pos.1 (by
    rw [card_erase_of_mem H.mem, H.four]; norm_num)
  obtain ⟨is, iT⟩ := mem_erase.1 hi
  refine (H.nn _ (card_pos.1 ?_)).trans (H.weak i iT is)
  rw [card_erase_of_mem iT, H.four]
  norm_num

/-- **The core of the game on `T` beats every underpaid `z`.** -/
theorem dom (z : T → ℝ) (z0 : ∀ i, 0 ≤ z i) (zle : ∑ i, z i ≤ 1) :
    ∃ x ∈ core (w v T d e), ∃ a b : T, a ≠ b ∧ z a < x a ∧ z b < x b ∧
      x a + x b ≤ v {d, a.1, b.1} - v {d, e} := by
  set s' : T := ⟨s, H.mem⟩ with hs
  have card3 : (univ.erase s').card = 3 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, H.card]
  -- `r` has the largest `z` among the three, `a` and `b` are the others
  obtain ⟨r, hr, rmax⟩ := exists_max_image (univ.erase s') z (card_pos.1 (by rw [card3]; norm_num))
  have card2 : ((univ.erase s').erase r).card = 2 := by rw [card_erase_of_mem hr, card3]
  obtain ⟨a, b, ab, e2⟩ := card_eq_two.1 card2
  have ha : a ∈ (univ.erase s').erase r := e2 ▸ mem_insert_self _ _
  have hb : b ∈ (univ.erase s').erase r := e2 ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨ar, as, -⟩ := by simpa only [mem_erase] using ha
  obtain ⟨br, bs, -⟩ := by simpa only [mem_erase] using hb
  have rs : r ≠ s' := (mem_erase.1 hr).1
  have all : (univ : Finset T) = {s', r, a, b} := by
    rw [← insert_erase (mem_univ s'), ← insert_erase hr, e2]
  have sum4 : ∀ x : T → ℝ, ∑ i, x i = x s' + x r + x a + x b := fun x => by
    rw [all, sum_insert (by simp [rs.symm, as.symm, bs.symm]),
      sum_insert (by simp [ar.symm, br.symm]), sum_pair ab]
    ring
  have val : ∀ i : T, i ≠ s' → i.1 ≠ s := fun i h k => h (Subtype.ext k)
  set p := v {d, e} with hp
  set S := v (T.erase s) with hS
  set h := 1 - p - S with hh
  set β := max A ((B - h) / 2) with hβ
  have h00 : 0 ≤ h := by have := H.h0; linarith
  have p00 : 0 ≤ p := H.p0
  have A00 := H.A0
  have B00 := H.B0
  have β1 : β < 1 / 6 := max_lt H.A6 H.Bh
  have βA : A ≤ β := le_max_left _ _
  have βB : (B - h) / 2 ≤ β := le_max_right _ _
  have M1 : A ≤ max A B := le_max_left _ _
  have M2 : B ≤ max A B := le_max_right _ _
  have βM : β ≤ max A B := max_le M1 (by linarith)
  have big := H.big
  have dab : 2 / 3 < v {d, a.1, b.1} - p :=
    H.dxy _ a.2 _ b.2 (val a as) (val b bs) (fun k => ab (Subtype.ext k))
  set δ := min (v {d, a.1, b.1} - p - 2 / 3) (S - 2 / 3 - max A B) / 4 with hδ
  have δ0 : 0 < δ := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have δ1 : δ ≤ (v {d, a.1, b.1} - p - 2 / 3) / 4 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have δ2 : δ ≤ (S - 2 / 3 - max A B) / 4 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set xa := max (z a + δ) β with hxa
  set xb := max (z b + δ) β with hxb
  set xr := S - xa - xb with hxr
  have rm : ∀ i : T, i ≠ s' → z i ≤ z r := fun i h => rmax i (mem_erase.2 ⟨h, mem_univ _⟩)
  have za := rm a as
  have zb := rm b bs
  have zt : z r + z a + z b ≤ 1 := by
    rw [sum4] at zle
    linarith [z0 s']
  have two : xa + xb ≤ 2 / 3 + 2 * δ := by
    have m1 : xa ≤ max (z a) β + δ :=
      max_le (by linarith [le_max_left (z a) β]) (by linarith [le_max_right (z a) β])
    have m2 : xb ≤ max (z b) β + δ :=
      max_le (by linarith [le_max_left (z b) β]) (by linarith [le_max_right (z b) β])
    have m3 : max (z a) β + max (z b) β ≤ 2 / 3 := by
      rcases max_cases (z a) β with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
        rcases max_cases (z b) β with ⟨e3, -⟩ | ⟨e3, -⟩ <;> rw [e1, e3] <;>
        linarith [z0 a, z0 b, z0 r]
    linarith
  have xaβ : β ≤ xa := le_max_right _ _
  have xbβ : β ≤ xb := le_max_right _ _
  have xrM : max A B ≤ xr := by linarith
  set x : T → ℝ := fun i => if i = s' then h else if i = r then xr else if i = a then xa else xb
    with hx
  have es : x s' = h := if_pos rfl
  have er : x r = xr := by simp only [hx, if_neg rs, if_true]
  have ea : x a = xa := by simp only [hx, if_neg as, if_neg ar, if_true]
  have eb : x b = xb := by simp only [hx, if_neg bs, if_neg br, if_neg ab.symm]
  have tot : ∑ i, x i = 1 - p := by rw [sum4, es, er, ea, eb]; linarith
  have mem4 : ∀ i : T, i = s' ∨ i = r ∨ i = a ∨ i = b := fun i => by
    have := mem_univ i
    rw [all] at this
    simpa only [mem_insert, mem_singleton] using this
  have nonneg : ∀ i, 0 ≤ x i := fun i => by
    rcases mem4 i with k | k | k | k <;> rw [k]
    · rw [es]; exact h00
    · rw [er]; linarith
    · rw [ea]; linarith
    · rw [eb]; linarith
  have geA : ∀ i, i ≠ s' → A ≤ x i := fun i is => by
    rcases mem4 i with k | k | k | k
    · exact absurd k is
    · rw [k, er]; linarith
    · rw [k, ea]; linarith
    · rw [k, eb]; linarith
  have inImp : x ∈ imputations (w v T d e) :=
    ⟨tot.trans H.w_univ.symm, fun i => by rw [H.w_single]; exact nonneg i⟩
  have inCore : x ∈ core (w v T d e) := by
    refine ⟨inImp, fun P => ?_⟩
    have le4 : P.card ≤ 4 := H.card ▸ card_le_univ P
    have c : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 ∨ P.card = 4 := by omega
    rcases c with c | c | c | c | c
    · rw [card_eq_zero] at c
      subst c
      rw [sum_empty, H.w_proper (H.ne_univ (by rw [card_empty]; norm_num)), map_empty]
      exact H.v0
    · obtain ⟨i, rfl⟩ := card_eq_one.1 c
      rw [H.w_single, sum_singleton]
      exact nonneg i
    · obtain ⟨i, j, ij, rfl⟩ := card_eq_two.1 c
      rw [sum_pair ij]
      refine (H.pair_le i j ij).trans ?_
      by_cases k : i = s'
      · have : j ≠ s' := fun k' => ij (k.trans k'.symm)
        linarith [geA j this, nonneg i]
      · linarith [geA i k, nonneg j]
    · have c1 : (Pᶜ).card = 1 := by rw [card_compl, H.card, c]
      obtain ⟨l, hl⟩ := card_eq_one.1 c1
      have eP : P = univ.erase l := by
        rw [← compl_compl P, hl, compl_singleton]
      have sm : ∑ i ∈ P, x i = 1 - p - x l := by
        rw [eP, sum_erase_eq_sub (mem_univ l), tot]
      rw [sm, eP, H.w_erase]
      by_cases ls : l = s'
      · rw [ls, es]
        show S ≤ 1 - p - h
        linarith
      have wk : v (T.erase l.1) ≤ B := H.weak _ l.2 (val l ls)
      refine wk.trans ?_
      have t4 := tot
      rw [sum4, es] at t4
      rcases mem4 l with k | k | k | k
      · exact absurd k ls
      · rw [k, er]; rw [er, ea, eb] at t4; linarith
      · rw [k, ea]; rw [er, ea, eb] at t4; linarith
      · rw [k, eb]; rw [er, ea, eb] at t4; linarith
    · have : P = univ := eq_univ_of_card P (c.trans H.card.symm)
      rw [this, H.w_univ, tot]
  refine ⟨x, inCore, a, b, ab, ?_, ?_, ?_⟩
  · rw [ea]; linarith [le_max_left (z a + δ) β]
  · rw [eb]; linarith [le_max_left (z b + δ) β]
  · rw [ea, eb]; linarith

/-- **Lemma G**: every stable set of the game on `T` gives a stable set of `v`. -/
theorem stable (W : Set (T → ℝ)) (hW : IsStable (w v T d e) W) :
    IsStable v (lifted T (cc v d e) W) := by
  have p00 : 0 ≤ v {d, e} := H.p0
  have qv := H.qv
  have Tne : T.Nonempty := ⟨s, H.mem⟩
  have dT : d ∉ T := by rw [← mem_compl, H.compl]; exact mem_insert_self _ _
  have eT : e ∉ T := by
    rw [← mem_compl, H.compl]; exact mem_insert_of_mem (mem_singleton_self _)
  have ccd : cc v d e d = v {d, e} := if_pos rfl
  have cce : cc v d e e = 0 := if_neg H.de.symm
  refine CoreAlone.core_alone_strict v T (cc v d e) H.zero Tne (fun i _ => ?_)
    (by rw [qv, ← H.cs]; exact H.nn _ Tne) (by rw [qv, H.cs]) ?_ W hW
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
  obtain ⟨x, xC, a, b, ab, la, lb, le⟩ := H.dom (fun i => y i.1) (fun i => y0 _)
    (by linarith [y0 d, y0 e])
  refine ⟨x, xC, ?_⟩
  set X := CoreAlone.point T (cc v d e) x with hX
  have XT : ∀ i : T, X i.1 = x i := fun i => by
    rw [hX]; unfold CoreAlone.point; simp only [dif_pos i.2, Subtype.coe_eta]
  have Xd : X d = v {d, e} := by
    rw [hX]; unfold CoreAlone.point; rw [dif_neg dT, ccd]
  have da : d ≠ a.1 := fun k => dT (k ▸ a.2)
  have db : d ≠ b.1 := fun k => dT (k ▸ b.2)
  have ab' : a.1 ≠ b.1 := fun k => ab (Subtype.ext k)
  refine ⟨{d, a.1, b.1}, insert_nonempty _ _, ?_, fun i hi => ?_⟩
  · rw [sum_insert (by simp [da, db]), sum_pair ab', Xd, XT, XT]; linarith
  · rcases mem_insert.1 hi with rfl | hi
    · rw [Xd]; exact yd
    rcases mem_insert.1 hi with rfl | hi
    · rw [XT]; exact la
    · rw [mem_singleton.1 hi, XT]; exact lb

/-- The game on `T` has a stable set (Theorem D if (a) holds, G4 if not). -/
theorem exists_W : ∃ W : Set (T → ℝ), IsStable (w v T d e) W := by
  set u := w v T d e with hu
  set s' : T := ⟨s, H.mem⟩ with hs
  have card := H.card
  have val : ∀ i : T, i ≠ s' → i.1 ≠ s := fun i h k => h (Subtype.ext k)
  have p00 : 0 ≤ v {d, e} := H.p0
  have h00 : v (T.erase s) ≤ 1 - v {d, e} := H.h0
  have A00 := H.A0
  have B00 := H.B0
  have A6 := H.A6
  have Bh := H.Bh
  have big := H.big
  have M1 : A ≤ max A B := le_max_left _ _
  have M2 : B ≤ max A B := le_max_right _ _
  have m_eq : ∀ i : T, FourD.m u i = 1 - v {d, e} - v (T.erase i.1) := fun i => by
    unfold FourD.m; rw [hu, H.w_univ, H.w_erase]
  have ms : FourD.m u s' = 1 - v {d, e} - v (T.erase s) := m_eq s'
  have mo : ∀ i : T, i ≠ s' → 1 - v {d, e} - B ≤ FourD.m u i := fun i h => by
    rw [m_eq]; linarith [H.weak _ i.2 (val i h)]
  have nonneg : ∀ i j : T, i ≠ j → 0 ≤ u {i, j} := fun i j ij => by
    rw [hu, H.w_pair i j ij]; exact H.nn _ (insert_nonempty _ _)
  have mono : ∀ i j r : T, i ≠ j → r ≠ i → r ≠ j → u {i, j} ≤ u (univ.erase r) := by
    intro i j r ij ri rj
    rw [hu, H.w_pair i j ij, H.w_erase]
    refine H.mono _ _ (insert_nonempty _ _) fun x hx => ?_
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_erase.2 ⟨fun k => ri (Subtype.ext k.symm), i.2⟩
    · rw [mem_singleton.1 hx]
      exact mem_erase.2 ⟨fun k => rj (Subtype.ext k.symm), j.2⟩
  -- (a) at every pair whose first player is not `s`
  have a_other : ∀ i j : T, i ≠ j → i ≠ s' → u {i, j} ≤ FourD.m u i := fun i j ij is => by
    have := H.pair_le i j ij
    have := mo i is
    rw [hu]
    rw [hu] at this
    linarith
  set J : Finset T := (univ.erase s').filter (fun j => FourD.m u s' < u {s', j}) with hJ
  by_cases hne : J.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne
    have hyp : FourD.Hyp u := by
      refine ⟨fun i => by rw [hu]; exact H.w_single i, nonneg, mono, fun i j ij => ?_⟩
      by_cases is : i = s'
      · subst is
        by_contra k
        rw [not_le] at k
        have : j ∈ J := by
          rw [hJ, mem_filter, mem_erase]
          exact ⟨⟨ij.symm, mem_univ _⟩, k⟩
        rw [hne] at this
        exact notMem_empty _ this
      · exact a_other i j ij is
    have σex : ∀ k : T, ∃ t, t ≠ k := fun k =>
      Fintype.exists_ne_of_one_lt_card (by rw [card]; norm_num) k
    choose σ hσ using σex
    exact ⟨_, FourD.theoremD card hyp σ hσ⟩
  · have mem : ∀ j ∈ J, j ≠ s' ∧ FourD.m u s' < u {s', j} := fun j hj => by
      rw [hJ, mem_filter, mem_erase] at hj
      exact ⟨hj.1.1, hj.2⟩
    have hyp : FourG.Hyp u s' J := by
      refine ⟨fun i => by rw [hu]; exact H.w_single i, nonneg, mono, fun i j ij nj => ?_,
        fun h => (mem _ h).1 rfl, hne, fun j hj => (mem j hj).2, fun j hj k l kl ks kj ls lj => ?_,
        fun _ => by rw [ms]; linarith, fun _ pos => ?_⟩
      · by_cases is : i = s'
        · subst is
          by_contra k
          rw [not_le] at k
          exact nj ⟨rfl, by
            rw [hJ, mem_filter, mem_erase]
            exact ⟨⟨ij.symm, mem_univ _⟩, k⟩⟩
        · exact a_other i j ij is
      · have h1 := (mem j hj).2
        rw [ms] at h1
        have h2 := mo k ks
        have h3 := mo l ls
        rw [hu, H.w_univ]
        rw [hu] at h1 h2 h3
        linarith
      · exfalso
        have sum : ∑ j ∈ univ.erase s', u {j, s'} ≤ 3 * A := by
          have := sum_le_card_nsmul (univ.erase s') (fun j => u {j, s'}) A fun j hj => by
            rw [hu]; exact H.pair_le j s' (mem_erase.1 hj).1
          rwa [card_erase_of_mem (mem_univ _), card_univ, card, nsmul_eq_mul,
            show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num] at this
        have e : u univ = 1 - v {d, e} := by rw [hu]; exact H.w_univ
        unfold FourD.f at pos
        linarith
    have σex : ∀ k : T, ∃ t, t ≠ k := fun k =>
      Fintype.exists_ne_of_one_lt_card (by rw [card]; norm_num) k
    choose σ hσ using σex
    exact ⟨_, FourG.theoremG4 card hyp σ hσ⟩

theorem solvable : Solvable v :=
  let ⟨_, hW⟩ := H.exists_W
  ⟨_, H.stable _ hW⟩

end Hyp

end VNM.LemmaG

#print axioms VNM.LemmaG.Hyp.stable
#print axioms VNM.LemmaG.Hyp.exists_W
#print axioms VNM.LemmaG.Hyp.solvable
