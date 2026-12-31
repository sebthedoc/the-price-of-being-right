import Theorem6

/-!
Theorem Z: if the game on `T` with total `v N` has an empty core, a stable set `W` of it, extended
by zeros, is a stable set of `v`. No constant sum, no superadditivity, any `T ≠ ∅`.
Corollary: a game with three players whose pairs are worth more than `2 v N` together is solvable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace VNM.ZeroPayment

open VNM.Product

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N)

/-- The game on `T` with total `v N`. -/
noncomputable abbrev w : Finset T → ℝ := sub v T (fun _ => 0)

lemma w_univ : w v T univ = v univ := by
  have : w v T univ = q v T (fun _ => 0) := ite_eq_left rfl
  rw [this]; unfold q; rw [sum_const_zero, sub_zero]

lemma w_proper {P : Finset T} (hP : P ≠ univ) :
    w v T P = v (P.map (Function.Embedding.subtype _)) := ite_eq_right hP

/-- **Theorem Z**. -/
theorem zero_payment (h0 : ∀ i, v {i} = 0) (v0 : v ∅ = 0) (hT : T.Nonempty)
    (hcore : core (w v T) = ∅) (W : Set (T → ℝ)) (hW : IsStable (w v T) W) :
    IsStable v (lifted T (fun _ => 0) W) := by
  have : Nonempty T := hT.to_subtype
  have wimp : ∀ z ∈ W, ∑ i, z i = v univ := fun z hz => (hW.1 hz).1.trans (w_univ v T)
  have single : ∀ i : T, ({i} : Finset T) ≠ univ → w v T {i} = 0 := fun i h => by
    rw [w_proper v T h, map_singleton, h0]
  have empty : w v T ∅ = 0 := by
    have ne : (∅ : Finset T) ≠ univ := univ_nonempty.ne_empty.symm
    rw [w_proper v T ne, map_empty, v0]
  have xnn : ∀ x ∈ W, ∀ i : T, 0 ≤ x i := fun x xW i => by
    by_cases k : ({i} : Finset T) = univ
    · -- one player: the core would not be empty
      have : x ∈ core (w v T) := by
        refine ⟨hW.1 xW, fun S => ?_⟩
        rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
        · rw [empty, sum_empty]
        · have all : ∀ l : T, l = i := fun l => mem_singleton.1 (k ▸ mem_univ l)
          have : S = univ := eq_univ_of_forall fun l => by rw [all l, ← all j]; exact hj
          rw [this, w_univ, wimp x xW]
      rw [hcore] at this
      exact this.elim
    · rw [← single i k]; exact (hW.1 xW).2 i
  set lift : (T → ℝ) → N → ℝ := fun z i => if h : i ∈ T then z ⟨i, h⟩ else 0 with hlift
  have ls : ∀ z (i : T), lift z i.1 = z i := fun z i => by
    simp only [hlift, dif_pos i.2, Subtype.coe_eta]
  have lo : ∀ z, ∀ i ∉ T, lift z i = 0 := fun z i h => by simp only [hlift, dif_neg h]
  have lmem : ∀ z ∈ W, lift z ∈ lifted T (fun _ => 0) W := fun z hz =>
    ⟨lo z, by rwa [show (fun i : T => lift z i.1) = z from funext (ls z)]⟩
  have msum : ∀ (y : N → ℝ) (P : Finset T),
      ∑ i ∈ P.map (Function.Embedding.subtype _), y i = ∑ i ∈ P, y i.1 := fun y P => sum_map _ _ _
  have split : ∀ y : N → ℝ, ∑ i, y i = (∑ i : T, y i.1) + ∑ i ∈ Tᶜ, y i := fun y => by
    rw [← sum_add_sum_compl T y, sum_coe_sort T y]
  have Kimp : lifted T (fun _ => 0) W ⊆ imputations v := by
    rintro y ⟨y1, y2⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [split, wimp _ y2, sum_eq_zero fun i hi => y1 i (mem_compl.1 hi), add_zero]
    · rw [h0]
      by_cases h : i ∈ T
      · exact xnn _ y2 ⟨i, h⟩
      · exact (y1 i h).ge
  refine isStable_of Kimp (fun x hx y hy => ?_) (fun y hy out => ?_)
  · rintro ⟨R, ne, le, lt⟩
    have RT : ∀ i ∈ R, i ∈ T := fun i hi => by
      by_contra h
      have := lt i hi
      rw [hx.1 i h, hy.1 i h] at this
      exact lt_irrefl _ this
    set P : Finset T := R.subtype (fun i => i ∈ T) with hP
    have map : P.map (Function.Embedding.subtype _) = R := by
      rw [hP, subtype_map, filter_true_of_mem RT]
    have ne' : P.Nonempty := by
      rw [← map_nonempty (f := Function.Embedding.subtype _), map]; exact ne
    have lt' : ∀ i ∈ P, y i.1 < x i.1 := fun i hi => lt i.1 (mem_subtype.1 hi)
    have pr : P ≠ univ := fun k => by
      have := sum_lt_sum_of_nonempty ne' lt'
      rw [k, wimp _ hy.2, wimp _ hx.2] at this
      exact lt_irrefl _ this
    exact hW.internal hx.2 hy.2 ⟨P, ne', by rw [w_proper v T pr, map, ← msum x, map]; exact le,
      lt'⟩
  · set z : T → ℝ := fun i => y i.1 with hz
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hy.2 i.1; rwa [h0] at this
    have y0 : ∀ i, 0 ≤ y i := fun i => by have := hy.2 i; rwa [h0] at this
    have zs : (∑ i, z i) + ∑ i ∈ Tᶜ, y i = v univ := by rw [← split, hy.1]
    have out0 : 0 ≤ ∑ i ∈ Tᶜ, y i := sum_nonneg fun i _ => y0 i
    have inside : ∀ (x' : T → ℝ) (P : Finset T), x' ∈ W → P.Nonempty → P ≠ univ →
        ∑ i ∈ P, x' i ≤ w v T P → (∀ i ∈ P, z i < x' i) →
        ∃ x ∈ lifted T (fun _ => 0) W, Dominates v x y := by
      intro x' P xW ne pr le lt
      refine ⟨lift x', lmem x' xW, P.map (Function.Embedding.subtype _), ne.map, ?_,
        fun i hi => ?_⟩
      · rw [msum, ← w_proper v T pr, sum_congr rfl fun i _ => ls x' i]; exact le
      · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
        exact (lt j hj).trans_eq (ls x' j).symm
    have imp : ∀ u : T → ℝ, (∑ i, u i = v univ) → (∀ i, 0 ≤ u i) → u ∈ imputations (w v T) := by
      intro u s u0
      refine ⟨s.trans (w_univ v T).symm, fun i => ?_⟩
      by_cases k : ({i} : Finset T) = univ
      · rw [k, w_univ, ← s, ← k, sum_singleton]
      · rw [single i k]; exact u0 i
    rcases out0.eq_or_lt with s | s
    · have zq : ∑ i, z i = v univ := by linarith
      have zW : z ∉ W := fun h => out ⟨fun i hi =>
        (sum_eq_zero_iff_of_nonneg fun i _ => y0 i).1 s.symm i (mem_compl.2 hi), h⟩
      obtain ⟨x', xW, R, ne, le, lt⟩ := hW.external (imp z zq z0) zW
      refine inside x' R xW ne (fun pr => ?_) le lt
      have := sum_lt_sum_of_nonempty ne lt
      rw [pr, wimp x' xW, zq] at this
      exact lt_irrefl _ this
    · have n0 : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
      set t := (∑ i ∈ Tᶜ, y i) / Fintype.card T with ht
      have t0 : 0 < t := div_pos s n0
      set z' : T → ℝ := fun i => z i + t with hz'
      have z's : ∑ i, z' i = v univ := by
        rw [hz', sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ht,
          mul_div_cancel₀ _ n0.ne', zs]
      have z'I : z' ∈ imputations (w v T) := imp z' z's fun i => by
        show 0 ≤ z i + t
        linarith [z0 i]
      have gt : ∀ i, z i < z' i := fun i => lt_add_of_pos_right _ t0
      by_cases z'W : z' ∈ W
      · have : z' ∉ core (w v T) := by rw [hcore]; exact Set.notMem_empty _
        have : ∃ P : Finset T, ∑ i ∈ P, z' i < w v T P := by
          by_contra h
          push Not at h
          exact this ⟨z'I, h⟩
        obtain ⟨P, lt⟩ := this
        have ne : P.Nonempty := by
          rcases P.eq_empty_or_nonempty with rfl | h
          · rw [sum_empty, empty] at lt
            exact absurd lt (lt_irrefl _)
          · exact h
        refine inside z' P z'W ne (fun pr => ?_) lt.le fun i _ => gt i
        rw [pr, w_univ, z's] at lt
        exact lt_irrefl _ lt
      · obtain ⟨x', xW, R, ne, le, lt⟩ := hW.external z'I z'W
        refine inside x' R xW ne (fun pr => ?_) le fun i hi => (gt i).trans (lt i hi)
        have := sum_lt_sum_of_nonempty ne lt
        rw [pr, wimp x' xW, z's] at this
        exact lt_irrefl _ this

/-! ### Three players -/

section Three

variable {M : Type*} [Fintype M] [DecidableEq M] (u : Finset M → ℝ)

/-- The quota of `i` when `j, k` are the other two. -/
noncomputable def om (i j k : M) : ℝ := (u {i, j} + u {i, k} - u {j, k}) / 2

/-- The segment on which `k` is paid `V - u{i,j} - 2t` and `i, j` share the rest. -/
def Seg (i j k : M) (x : M → ℝ) : Prop :=
  ∃ t, 0 ≤ t ∧ 2 * t ≤ u univ - u {i, j} ∧ x i = om u i j k + t ∧ x j = om u j i k + t ∧
    x k = u univ - u {i, j} - 2 * t

/-- The three segments. -/
def W3 (a b c : M) : Set (M → ℝ) := {x | Seg u a b c x ∨ Seg u a c b x ∨ Seg u b c a x}

variable {u}

/-- A game on three players with empty core (pairs at most the total) has a stable set. -/
theorem three_stable (a b c : M) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : (univ : Finset M) = {a, b, c}) (s1 : u {a} = 0) (s2 : u {b} = 0) (s3 : u {c} = 0)
    (le1 : u {a, b} ≤ u univ) (le2 : u {a, c} ≤ u univ) (le3 : u {b, c} ≤ u univ)
    (big : 2 * u univ < u {a, b} + u {a, c} + u {b, c}) : IsStable u (W3 u a b c) := by
  have sum3 : ∀ x : M → ℝ, ∑ l, x l = x a + x b + x c := fun x => by
    rw [all, sum_insert (by simp [ab, ac]), sum_pair bc]; ring
  have cases3 : ∀ l : M, l = a ∨ l = b ∨ l = c := fun l => by
    have := mem_univ l
    rwa [all, mem_insert, mem_insert, mem_singleton] at this
  have imp : ∀ x : M → ℝ, x ∈ imputations u ↔
      x a + x b + x c = u univ ∧ 0 ≤ x a ∧ 0 ≤ x b ∧ 0 ≤ x c := by
    intro x
    unfold imputations
    rw [Set.mem_setOf_eq, sum3]
    refine and_congr_right fun _ => ⟨fun h => ⟨s1 ▸ h a, s2 ▸ h b, s3 ▸ h c⟩, fun h l => ?_⟩
    rcases cases3 l with rfl | rfl | rfl
    exacts [s1 ▸ h.1, s2 ▸ h.2.1, s3 ▸ h.2.2]
  have e1 : u {b, a} = u {a, b} := by rw [pair_comm]
  have e2 : u {c, a} = u {a, c} := by rw [pair_comm]
  have e3 : u {c, b} = u {b, c} := by rw [pair_comm]
  -- the coordinates of the points of the three segments
  have coords : ∀ x ∈ W3 u a b c, ∃ t, 0 ≤ t ∧
      ((2 * t ≤ u univ - u {a, b} ∧ x a = om u a b c + t ∧ x b = om u b a c + t ∧
          x c = u univ - u {a, b} - 2 * t) ∨
        (2 * t ≤ u univ - u {a, c} ∧ x a = om u a b c + t ∧ x c = om u c a b + t ∧
          x b = u univ - u {a, c} - 2 * t) ∨
        (2 * t ≤ u univ - u {b, c} ∧ x b = om u b a c + t ∧ x c = om u c a b + t ∧
          x a = u univ - u {b, c} - 2 * t)) := by
    have o1 : om u a c b = om u a b c := by unfold om; rw [e3]; ring
    have o2 : om u b c a = om u b a c := by unfold om; simp only [e1, e2, e3]; ring
    have o3 : om u c b a = om u c a b := by unfold om; simp only [e1, e2, e3]; ring
    rintro x (⟨t, t0, h⟩ | ⟨t, t0, h1, h2, h3, h4⟩ | ⟨t, t0, h1, h2, h3, h4⟩)
    · exact ⟨t, t0, Or.inl h⟩
    · rw [o1] at h2
      exact ⟨t, t0, Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)⟩
    · rw [o2] at h2; rw [o3] at h3
      exact ⟨t, t0, Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)⟩
  have oa : om u a b c = (u {a, b} + u {a, c} - u {b, c}) / 2 := rfl
  have ob : om u b a c = (u {a, b} + u {b, c} - u {a, c}) / 2 := by unfold om; rw [e1]
  have oc : om u c a b = (u {a, c} + u {b, c} - u {a, b}) / 2 := by unfold om; rw [e2, e3]
  have oa0 : 0 ≤ om u a b c := by linarith
  have ob0 : 0 ≤ om u b a c := by linarith
  have oc0 : 0 ≤ om u c a b := by linarith
  have pab : om u a b c + om u b a c = u {a, b} := by linarith
  have pac : om u a b c + om u c a b = u {a, c} := by linarith
  have pbc : om u b a c + om u c a b = u {b, c} := by linarith
  have ga : u univ - u {b, c} < om u a b c := by linarith
  have gb : u univ - u {a, c} < om u b a c := by linarith
  have gc : u univ - u {a, b} < om u c a b := by linarith
  have Wimp : W3 u a b c ⊆ imputations u := by
    intro x hx
    obtain ⟨t, t0, h | h | h⟩ := coords x hx <;> obtain ⟨h1, h2, h3, h4⟩ := h <;>
      refine (imp x).2 ⟨by linarith, ?_, ?_, ?_⟩ <;> linarith
  refine isStable_of Wimp (fun x hx y hy => ?_) (fun y hy out => ?_)
  · rintro ⟨S, ne, le, lt⟩
    have X := (imp x).1 (Wimp hx)
    have Y := (imp y).1 (Wimp hy)
    -- only pairs can dominate
    have pair : (y a < x a ∧ y b < x b ∧ x a + x b ≤ u {a, b}) ∨
        (y a < x a ∧ y c < x c ∧ x a + x c ≤ u {a, c}) ∨
        (y b < x b ∧ y c < x c ∧ x b + x c ≤ u {b, c}) := by
      have mem : ∀ l ∈ S, l = a ∨ l = b ∨ l = c := fun l _ => cases3 l
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
      · have : S = univ := eq_univ_of_forall fun l => by
          rcases cases3 l with rfl | rfl | rfl <;> assumption
        rw [this, sum3] at le
        linarith [lt a ha, lt b hb, lt c hc]
      · have : S = {a, b} := by
          ext l; rw [mem_insert, mem_singleton]
          refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> assumption⟩
          rcases mem l h with rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl, absurd h hc]
        rw [this, sum_pair ab] at le
        exact Or.inl ⟨lt a ha, lt b hb, le⟩
      · have : S = {a, c} := by
          ext l; rw [mem_insert, mem_singleton]
          refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> assumption⟩
          rcases mem l h with rfl | rfl | rfl
          exacts [Or.inl rfl, absurd h hb, Or.inr rfl]
        rw [this, sum_pair ac] at le
        exact Or.inr (Or.inl ⟨lt a ha, lt c hc, le⟩)
      · have : S = {a} := by
          ext l; rw [mem_singleton]
          refine ⟨fun h => ?_, fun h => h ▸ ha⟩
          rcases mem l h with rfl | rfl | rfl
          exacts [rfl, absurd h hb, absurd h hc]
        rw [this, sum_singleton, s1] at le
        linarith [lt a ha, Y.2.1]
      · have : S = {b, c} := by
          ext l; rw [mem_insert, mem_singleton]
          refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> assumption⟩
          rcases mem l h with rfl | rfl | rfl
          exacts [absurd h ha, Or.inl rfl, Or.inr rfl]
        rw [this, sum_pair bc] at le
        exact Or.inr (Or.inr ⟨lt b hb, lt c hc, le⟩)
      · have : S = {b} := by
          ext l; rw [mem_singleton]
          refine ⟨fun h => ?_, fun h => h ▸ hb⟩
          rcases mem l h with rfl | rfl | rfl
          exacts [absurd h ha, rfl, absurd h hc]
        rw [this, sum_singleton, s2] at le
        linarith [lt b hb, Y.2.2.1]
      · have : S = {c} := by
          ext l; rw [mem_singleton]
          refine ⟨fun h => ?_, fun h => h ▸ hc⟩
          rcases mem l h with rfl | rfl | rfl
          exacts [absurd h ha, absurd h hb, rfl]
        rw [this, sum_singleton, s3] at le
        linarith [lt c hc, Y.2.2.2]
      · obtain ⟨l, hl⟩ := ne
        rcases mem l hl with rfl | rfl | rfl
        exacts [absurd hl ha, absurd hl hb, absurd hl hc]
    obtain ⟨t, t0, h | h | h⟩ := coords x hx <;> obtain ⟨h1, h2, h3, h4⟩ := h <;>
      obtain ⟨s, s0, k | k | k⟩ := coords y hy <;> obtain ⟨k1, k2, k3, k4⟩ := k <;>
      rcases pair with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;> linarith
  · obtain ⟨tot, ya, yb, yc⟩ := (imp y).1 hy
    have mk : ∀ x : M → ℝ, x ∈ W3 u a b c → ∀ i j : M, i ≠ j → y i < x i → y j < x j →
        x i + x j ≤ u {i, j} → ∃ x ∈ W3 u a b c, Dominates u x y := by
      intro x hx i j ij hi hj le
      refine ⟨x, hx, {i, j}, insert_nonempty _ _, by rw [sum_pair ij]; exact le, fun l hl => ?_⟩
      rcases mem_insert.1 hl with rfl | hl
      · exact hi
      · rw [mem_singleton.1 hl]; exact hj
    -- a point of a segment with given coordinates
    have pt : ∀ p q r : ℝ, ∃ x : M → ℝ, x a = p ∧ x b = q ∧ x c = r := fun p q r =>
      ⟨fun l => if l = a then p else if l = b then q else r, by simp, by simp [ab.symm],
        by simp [ac.symm, bc.symm]⟩
    have segab : ∀ t, 0 ≤ t → 2 * t ≤ u univ - u {a, b} → ∃ x ∈ W3 u a b c,
        x a = om u a b c + t ∧ x b = om u b a c + t ∧ x c = u univ - u {a, b} - 2 * t := by
      intro t t0 t1
      obtain ⟨x, h1, h2, h3⟩ := pt (om u a b c + t) (om u b a c + t) (u univ - u {a, b} - 2 * t)
      exact ⟨x, Or.inl ⟨t, t0, t1, h1, h2, h3⟩, h1, h2, h3⟩
    have segac : ∀ t, 0 ≤ t → 2 * t ≤ u univ - u {a, c} → ∃ x ∈ W3 u a b c,
        x a = om u a b c + t ∧ x c = om u c a b + t ∧ x b = u univ - u {a, c} - 2 * t := by
      intro t t0 t1
      obtain ⟨x, h1, h2, h3⟩ := pt (om u a b c + t) (u univ - u {a, c} - 2 * t) (om u c a b + t)
      have o : om u a c b = om u a b c := by unfold om; rw [e3]; ring
      exact ⟨x, Or.inr (Or.inl ⟨t, t0, t1, by rw [o]; exact h1, h3, h2⟩), h1, h3, h2⟩
    have segbc : ∀ t, 0 ≤ t → 2 * t ≤ u univ - u {b, c} → ∃ x ∈ W3 u a b c,
        x b = om u b a c + t ∧ x c = om u c a b + t ∧ x a = u univ - u {b, c} - 2 * t := by
      intro t t0 t1
      obtain ⟨x, h1, h2, h3⟩ := pt (u univ - u {b, c} - 2 * t) (om u b a c + t) (om u c a b + t)
      have o2 : om u b c a = om u b a c := by unfold om; simp only [e1, e2, e3]; ring
      have o3 : om u c b a = om u c a b := by unfold om; simp only [e1, e2, e3]; ring
      exact ⟨x, Or.inr (Or.inr ⟨t, t0, t1, by rw [o2]; exact h2, by rw [o3]; exact h3, h1⟩),
        h2, h3, h1⟩
    -- two players below their quotas
    by_cases Aab : y a < om u a b c ∧ y b < om u b a c
    · obtain ⟨x, hx, h1, h2, -⟩ := segab 0 le_rfl (by linarith)
      exact mk x hx a b ab (by linarith [Aab.1]) (by linarith [Aab.2]) (by linarith)
    by_cases Aac : y a < om u a b c ∧ y c < om u c a b
    · obtain ⟨x, hx, h1, h2, -⟩ := segac 0 le_rfl (by linarith)
      exact mk x hx a c ac (by linarith [Aac.1]) (by linarith [Aac.2]) (by linarith)
    by_cases Abc : y b < om u b a c ∧ y c < om u c a b
    · obtain ⟨x, hx, h1, h2, -⟩ := segbc 0 le_rfl (by linarith)
      exact mk x hx b c bc (by linarith [Abc.1]) (by linarith [Abc.2]) (by linarith)
    -- two players at or above their quotas
    have two : (om u a b c ≤ y a ∧ om u b a c ≤ y b) ∨ (om u a b c ≤ y a ∧ om u c a b ≤ y c) ∨
        (om u b a c ≤ y b ∧ om u c a b ≤ y c) := by
      rcases lt_or_ge (y a) (om u a b c) with h | h
      · exact Or.inr (Or.inr ⟨not_lt.1 fun k => Aab ⟨h, k⟩, not_lt.1 fun k => Aac ⟨h, k⟩⟩)
      rcases lt_or_ge (y b) (om u b a c) with h' | h'
      · exact Or.inr (Or.inl ⟨h, not_lt.1 fun k => Abc ⟨h', k⟩⟩)
      · exact Or.inl ⟨h, h'⟩
    rcases two with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rcases lt_trichotomy (y a - om u a b c) (y b - om u b a c) with d | d | d
      · set t := (y a - om u a b c + (y a - om u a b c + (y b - om u b a c)) / 2) / 2 with ht
        obtain ⟨x, hx, h1, h2, h3⟩ := segab t (by linarith) (by linarith)
        exact mk x hx a c ac (by linarith) (by linarith) (by linarith)
      · exact absurd (Or.inl ⟨y a - om u a b c, by linarith, by linarith, by ring, by linarith,
          by linarith⟩) out
      · set t := (y b - om u b a c + (y a - om u a b c + (y b - om u b a c)) / 2) / 2 with ht
        obtain ⟨x, hx, h1, h2, h3⟩ := segab t (by linarith) (by linarith)
        exact mk x hx b c bc (by linarith) (by linarith) (by linarith)
    · rcases lt_trichotomy (y a - om u a b c) (y c - om u c a b) with d | d | d
      · set t := (y a - om u a b c + (y a - om u a b c + (y c - om u c a b)) / 2) / 2 with ht
        obtain ⟨x, hx, h1, h2, h3⟩ := segac t (by linarith) (by linarith)
        exact mk x hx a b ab (by linarith) (by linarith) (by linarith)
      · have o : om u a c b = om u a b c := by unfold om; rw [e3]; ring
        exact absurd (Or.inr (Or.inl ⟨y a - om u a b c, by linarith, by linarith,
          by rw [o]; ring, by linarith, by linarith⟩)) out
      · set t := (y c - om u c a b + (y a - om u a b c + (y c - om u c a b)) / 2) / 2 with ht
        obtain ⟨x, hx, h1, h2, h3⟩ := segac t (by linarith) (by linarith)
        exact mk x hx c b bc.symm (by linarith) (by linarith) (by rw [e3]; linarith)
    · rcases lt_trichotomy (y b - om u b a c) (y c - om u c a b) with d | d | d
      · set t := (y b - om u b a c + (y b - om u b a c + (y c - om u c a b)) / 2) / 2 with ht
        obtain ⟨x, hx, h1, h2, h3⟩ := segbc t (by linarith) (by linarith)
        exact mk x hx b a ab.symm (by linarith) (by linarith) (by rw [e1]; linarith)
      · have o2 : om u b c a = om u b a c := by unfold om; simp only [e1, e2, e3]; ring
        have o3 : om u c b a = om u c a b := by unfold om; simp only [e1, e2, e3]; ring
        exact absurd (Or.inr (Or.inr ⟨y b - om u b a c, by linarith, by linarith,
          by rw [o2]; ring, by rw [o3]; linarith, by linarith⟩)) out
      · set t := (y c - om u c a b + (y b - om u b a c + (y c - om u c a b)) / 2) / 2 with ht
        obtain ⟨x, hx, h1, h2, h3⟩ := segbc t (by linarith) (by linarith)
        exact mk x hx c a ac.symm (by linarith) (by linarith) (by rw [e2]; linarith)

end Three

/-- **Corollary.** Three players whose pairs are together worth more than `2 v N`. -/
theorem solvable_of_three (h0 : ∀ i, v {i} = 0) (v0 : v ∅ = 0) (i j k : N) (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) (le1 : v {i, j} ≤ v univ) (le2 : v {i, k} ≤ v univ)
    (le3 : v {j, k} ≤ v univ) (big : 2 * v univ < v {i, j} + v {i, k} + v {j, k}) :
    Solvable v := by
  set T : Finset N := {i, j, k} with hT
  have mi : i ∈ T := by simp [hT]
  have mj : j ∈ T := by simp [hT]
  have mk' : k ∈ T := by simp [hT]
  set a : T := ⟨i, mi⟩
  set b : T := ⟨j, mj⟩
  set c : T := ⟨k, mk'⟩
  have ab : a ≠ b := fun h => ij (congrArg Subtype.val h)
  have ac : a ≠ c := fun h => ik (congrArg Subtype.val h)
  have bc : b ≠ c := fun h => jk (congrArg Subtype.val h)
  have all : (univ : Finset T) = {a, b, c} := by
    refine (eq_univ_of_forall fun l => ?_).symm
    have := l.2
    simp only [hT, mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · rw [show l = a from Subtype.ext h]; simp
    · rw [show l = b from Subtype.ext h]; simp
    · rw [show l = c from Subtype.ext h]; simp
  have card : Fintype.card T = 3 := by
    rw [← card_univ, all, card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
  have small : ∀ S : Finset T, S.card < 3 → S ≠ univ := fun S h e => by
    rw [e, card_univ, card] at h
    exact lt_irrefl _ h
  have s : ∀ l : T, w v T {l} = 0 := fun l => by
    rw [w_proper v T (small _ (by rw [card_singleton]; norm_num)), map_singleton, h0]
  have p : ∀ l m : T, l ≠ m → w v T {l, m} = v {l.1, m.1} := fun l m lm => by
    rw [w_proper v T (small _ (by rw [card_pair lm]; norm_num)), map_insert, map_singleton]
    rfl
  have big' : 2 * w v T univ < w v T {a, b} + w v T {a, c} + w v T {b, c} := by
    rw [w_univ, p a b ab, p a c ac, p b c bc]; exact big
  have st : IsStable (w v T) (W3 (w v T) a b c) :=
    three_stable a b c ab ac bc all (s a) (s b) (s c) (by rw [w_univ, p a b ab]; exact le1)
      (by rw [w_univ, p a c ac]; exact le2) (by rw [w_univ, p b c bc]; exact le3) big'
  have hc : core (w v T) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have t := hx.1.1
    rw [all, sum_insert (by simp [ab, ac]), sum_pair bc] at t
    have h1 := hx.2 {a, b}
    have h2 := hx.2 {a, c}
    have h3 := hx.2 {b, c}
    rw [sum_pair ab] at h1
    rw [sum_pair ac] at h2
    rw [sum_pair bc] at h3
    rw [← all] at t
    linarith
  exact ⟨_, zero_payment v T h0 v0 ⟨i, mi⟩ hc _ st⟩

/-! ### An explicit member -/

/-- Seven players; a coalition wins when it holds two of the first three. -/
noncomputable def member : Finset (Fin 7) → ℝ :=
  fun S => if 2 ≤ (S ∩ {0, 1, 2}).card then 1 else 0

lemma member_solvable : Solvable member := by
  have h : ∀ S : Finset (Fin 7), ∀ n, (S ∩ {0, 1, 2}).card = n → member S = if 2 ≤ n then 1 else 0 :=
    fun S n h => by unfold member; rw [h]
  have N1 : member univ = 1 := by rw [h univ 3 (by decide)]; norm_num
  have p01 : member {0, 1} = 1 := by rw [h _ 2 (by decide)]; norm_num
  have p02 : member {0, 2} = 1 := by rw [h _ 2 (by decide)]; norm_num
  have p12 : member {1, 2} = 1 := by rw [h _ 2 (by decide)]; norm_num
  refine solvable_of_three member (fun i => ?_) ?_ 0 1 2 (by decide) (by decide) (by decide)
    (by rw [p01, N1]) (by rw [p02, N1]) (by rw [p12, N1]) (by rw [N1, p01, p02, p12]; norm_num)
  · have : ∀ i : Fin 7, ({i} ∩ {0, 1, 2} : Finset (Fin 7)).card ≤ 1 := by decide
    unfold member
    rw [if_neg (by have := this i; omega)]
  · rw [h ∅ 0 (by decide)]; norm_num

end VNM.ZeroPayment

#print axioms VNM.ZeroPayment.zero_payment
#print axioms VNM.ZeroPayment.three_stable
#print axioms VNM.ZeroPayment.solvable_of_three
#print axioms VNM.ZeroPayment.member_solvable
