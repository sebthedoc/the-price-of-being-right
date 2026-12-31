import ZeroD
import TheoremU
import EqualHigh
import Theorem13

/-!
The near-equal six-player theorems joined.  `0 < a < 1/11`, `ε ≤ a/25`, `b + ε ≤ 1/2`.
`near_joint` lists the ranges by class of system; `near_all` is the statement with no exceptional
class, for `a ≤ 1/15` and `2a + 5ε < b`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset
open scoped Classical

namespace VNM.Joint

open VNM.NearEqualAll VNM.LargeNear VNM.ZeroD

variable {v : Finset (Fin 6) → ℝ} {a b ε : ℝ}

/-- Four players with all triples strong exclude a design. -/
lemma not_design (h : Setting v a b ε) (hQ : HasQ v) : ¬ Design v := by
  intro D
  obtain ⟨Q, four, strong⟩ := hQ
  have c : Qᶜ.card = 2 := by rw [card_compl, four]; rfl
  obtain ⟨x, y, xy, er⟩ := card_eq_two.1 c
  obtain ⟨k, l, m, n, kl, km, kn, lm, ln, mn, eQ⟩ := card_eq_four.1 four
  have xQ : x ∉ Q := mem_compl.1 (by rw [er]; simp)
  have yQ : y ∉ Q := mem_compl.1 (by rw [er]; simp)
  have mQ : ∀ t ∈ ({k, l, m, n} : Finset (Fin 6)), t ≠ x ∧ t ≠ y := fun t ht =>
    ⟨fun c => xQ (c ▸ eQ ▸ ht), fun c => yQ (c ▸ eQ ▸ ht)⟩
  have kx := (mQ k (by simp)).1
  have ky := (mQ k (by simp)).2
  have lx := (mQ l (by simp)).1
  have ly := (mQ l (by simp)).2
  have mx := (mQ m (by simp)).1
  have my := (mQ m (by simp)).2
  have nx := (mQ n (by simp)).1
  have ny := (mQ n (by simp)).2
  -- the two triples of `Q` through `{k,l}`
  have e1 : Q.erase n = {k, l, m} := by
    rw [eQ]; ext t
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2 | h2 | h2⟩ <;> tauto
    · rintro (h1 | h1 | h1) <;> subst h1 <;> simp [kn, ln, mn]
  have e2 : Q.erase m = {k, l, n} := by
    rw [eQ]; ext t
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2 | h2 | h2⟩ <;> tauto
    · rintro (h1 | h1 | h1) <;> subst h1 <;> simp [km, lm, mn.symm]
  have s1 : St v {k, l, m} := e1 ▸ strong n (eQ ▸ by simp)
  have s2 : St v {k, l, n} := e2 ▸ strong m (eQ ▸ by simp)
  have univ6 : (univ : Finset (Fin 6)) = {k, l, m, n, x, y} := by
    have : (univ : Finset (Fin 6)) = Q ∪ Qᶜ := (union_compl Q).symm
    rw [this, er, eQ]; ext t; simp only [mem_union, mem_insert, mem_singleton, or_assoc]
  have memu : ∀ t : Fin 6, t = k ∨ t = l ∨ t = m ∨ t = n ∨ t = x ∨ t = y := fun t => by
    have := mem_univ t
    rw [univ6] at this
    simpa only [mem_insert, mem_singleton] using this
  have compl3 : ∀ z w : Fin 6, (z = x ∧ w = y) ∨ (z = y ∧ w = x) →
      ({k, l, z} : Finset (Fin 6))ᶜ = {m, n, w} := by
    intro z w zw
    have zk : z ≠ k := by rcases zw with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> [exact kx.symm; exact ky.symm]
    have zl : z ≠ l := by rcases zw with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> [exact lx.symm; exact ly.symm]
    have zm : z ≠ m := by rcases zw with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> [exact mx.symm; exact my.symm]
    have zn : z ≠ n := by rcases zw with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> [exact nx.symm; exact ny.symm]
    have wk : w ≠ k := by rcases zw with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> [exact ky.symm; exact kx.symm]
    have wl : w ≠ l := by rcases zw with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> [exact ly.symm; exact lx.symm]
    have wz : w ≠ z := by
      rcases zw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact xy.symm; exact xy]
    ext t
    simp only [mem_compl, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases memu t with e' | e' | e' | e' | e' | e'
      · exact absurd e' h1
      · exact absurd e' h2
      · exact Or.inl e'
      · exact Or.inr (Or.inl e')
      all_goals
        right; right
        rcases zw with ⟨z1, w1⟩ | ⟨z1, w1⟩
        all_goals first
          | exact e'.trans w1.symm
          | exact absurd (e'.trans z1.symm) h3
    · rintro (e' | e' | e') <;> subst e'
      · exact ⟨km.symm, lm.symm, zm.symm⟩
      · exact ⟨kn.symm, ln.symm, zn.symm⟩
      · exact ⟨wk, wl, wz⟩
  -- `{k,l}` lies in two strong triples of `Q`, so `{k,l,x}` and `{k,l,y}` are weak
  have weak : ∀ z, z = x ∨ z = y → ¬ St v {k, l, z} := by
    intro z zz s3
    have zk : z ≠ k := by rcases zz with h1 | h1 <;> rw [h1] <;> [exact kx.symm; exact ky.symm]
    have zl : z ≠ l := by rcases zz with h1 | h1 <;> rw [h1] <;> [exact lx.symm; exact ly.symm]
    have zm : z ≠ m := by rcases zz with h1 | h1 <;> rw [h1] <;> [exact mx.symm; exact my.symm]
    have zn : z ≠ n := by rcases zz with h1 | h1 <;> rw [h1] <;> [exact nx.symm; exact ny.symm]
    have sub : ({m, n, z} : Finset (Fin 6)) ⊆
        univ.filter fun t => t ≠ k ∧ t ≠ l ∧ St v {k, l, t} := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases ht with e' | e' | e' <;> subst e'
      · exact ⟨km.symm, lm.symm, s1⟩
      · exact ⟨kn.symm, ln.symm, s2⟩
      · exact ⟨zk, zl, s3⟩
    have card : ({m, n, z} : Finset (Fin 6)).card = 3 := by
      rw [card_insert_of_notMem (by simp [mn, zm.symm]), card_pair zn.symm]
    have := card_le_card sub
    have D' := D k l kl
    unfold sdeg at D'
    omega
  -- then `{m,n,x}` and `{m,n,y}` are strong
  have st : ∀ z w, (z = x ∧ w = y) ∨ (z = y ∧ w = x) → St v {m, n, w} := fun z w zw => by
    rw [← compl3 z w zw, h.compl]
    exact weak z (by rcases zw with ⟨h1, -⟩ | ⟨h1, -⟩ <;> [exact Or.inl h1; exact Or.inr h1])
  have sy := st x y (Or.inl ⟨rfl, rfl⟩)
  have sx := st y x (Or.inr ⟨rfl, rfl⟩)
  -- and `{m,n}` lies in four
  have e3 : Q.erase k = {m, n, l} := by
    rw [eQ]; ext t
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2 | h2 | h2⟩ <;> tauto
    · rintro (h1 | h1 | h1) <;> subst h1 <;> simp [km.symm, kn.symm, kl.symm]
  have s3 : St v {m, n, l} := e3 ▸ strong k (eQ ▸ by simp)
  have sub : ({l, x, y} : Finset (Fin 6)) ⊆
      univ.filter fun t => t ≠ m ∧ t ≠ n ∧ St v {m, n, t} := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases ht with e' | e' | e' <;> subst e'
    · exact ⟨lm, ln, s3⟩
    · exact ⟨mx.symm, nx.symm, sx⟩
    · exact ⟨my.symm, ny.symm, sy⟩
  have card : ({l, x, y} : Finset (Fin 6)).card = 3 := by
    rw [card_insert_of_notMem (by simp [lx, ly]), card_pair xy]
  have := card_le_card sub
  have D' := D m n mn
  unfold sdeg at D'
  omega

/-- Theorem U applied to a near-equal game that is not a design. -/
lemma byU (h : Setting v a b ε) (ε25 : ε ≤ a / 25) (b1 : 2 * a + 5 * ε < b)
    (b2 : b ≤ 1 / 2 - a - 2 * ε) (nd : ¬ Design v) : Solvable v := by
  have a0 := h.a0
  have a11 := h.a11
  have ε0 := h.ε0
  obtain ⟨d, e, de, three⟩ := (dichotomy h).resolve_left nd
  set T : Finset (Fin 6) := univ \ {d, e} with hT
  have four : T.card = 4 := by
    rw [hT, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair de]
  have hTc : Tᶜ = {d, e} := by
    rw [hT, compl_eq_univ_sdiff, _root_.sdiff_sdiff_eq_self (subset_univ _)]
  set S := univ.filter fun t => t ≠ d ∧ t ≠ e ∧ St v {d, e, t} with hS
  have sub : S ⊆ T := fun t ht => by
    have := (mem_filter.1 ht).2
    exact mem_sdiff.2 ⟨mem_univ _, by simp [this.1, this.2.1]⟩
  have S3 : 3 ≤ S.card := three
  -- the exceptional player
  obtain ⟨u, uT, rest⟩ : ∃ u ∈ T, ∀ t ∈ T, t ≠ u → t ∈ S := by
    have c : (T \ S).card ≤ 1 := by rw [card_sdiff_of_subset sub, four]; omega
    by_cases ne : (T \ S).Nonempty
    · obtain ⟨u, hu⟩ := ne
      refine ⟨u, (mem_sdiff.1 hu).1, fun t tT tu => ?_⟩
      by_contra tS
      exact tu (card_le_one.1 c t (mem_sdiff.2 ⟨tT, tS⟩) u hu)
    · obtain ⟨u, hu⟩ : T.Nonempty := card_pos.1 (by omega)
      refine ⟨u, hu, fun t tT _ => ?_⟩
      by_contra tS
      exact ne ⟨t, mem_sdiff.2 ⟨tT, tS⟩⟩
  refine VNM.TheoremU.solvable (v := v) (T := T) (d := d) (e := e) (u := ⟨u, uT⟩) (a := a)
    (b := b) (ε := ε) ?_
  refine ⟨h.zero, h.sa, h.cs, h.one, de, hTc, four, ε0, ε25, a0, by linarith, b1, b2,
    fun i j ij => h.pair i j ij, fun S' k => ?_, fun t tu => ?_⟩
  · by_cases s : St v S'
    · have := (h.strong S' k s).1
      linarith [h.b2]
    · exact (h.weak S' k s).1
  · have tS := rest t.1 t.2 fun c => tu (Subtype.ext c)
    have := (mem_filter.1 tS).2
    refine (h.strong _ ?_ this.2.2).1
    rw [card_insert_of_notMem (by simp [de, this.1.symm]), card_pair this.2.1.symm]

/-- **The joint theorem.** -/
theorem near_joint (h : Near v a b ε) (a0 : 0 < a) (a11 : a < 1 / 11) (ε25 : ε ≤ a / 25)
    (bε : b + ε ≤ 1 / 2)
    (range : (b < 3 * a / 2 ∧ 13 * ε ≤ 3 * a / 2 - b) ∨
      (HasQ v ∧ a + 2 * ε ≤ b ∧ b ≤ 2 * a + 5 * ε) ∨
      (¬ Design v ∧ 2 * a + 5 * ε < b) ∨
      (1 + (a + ε) / 2 + 2 * ε) / 3 + a + 2 * ε < b ∨
      (ε = 0 ∧ 1 / 3 + a < b)) : Solvable v := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h.pairs {0, 1} (by decide))
  have S : Setting v a b ε := ⟨h, a0, a11, by linarith, bε⟩
  rcases range with ⟨b1, b2⟩ | ⟨hQ, b1, b2⟩ | ⟨nd, b1⟩ | b1 | ⟨e0, b1⟩
  · exact VNM.NearEqualAll.near_equal v a b ε a0 a11 b1 (by linarith) b2 h
  · exact VNM.ZeroD.near h b1 (by linarith) hQ
  · by_cases b2 : b ≤ 1 / 2 - a - 2 * ε
    · exact byU S ε25 b1 b2 nd
    · rw [not_le] at b2
      exact near_large S (by linarith) (by linarith) nd
  · exact near_large_all S (by linarith) b1
  · subst e0
    exact VNM.EqualHigh.solvable ⟨h, by linarith, b1, by linarith⟩

/-- Systems with four players whose triples are all strong: everything up to `3a/2 - 13ε`, and
everything from `a + 2ε` on.  These two overlap when `ε ≤ a/30`. -/
theorem withQ (h : Near v a b ε) (a0 : 0 < a) (a11 : a < 1 / 11) (ε30 : ε ≤ a / 30)
    (bε : b + ε ≤ 1 / 2) (hQ : HasQ v) : Solvable v := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h.pairs {0, 1} (by decide))
  have S : Setting v a b ε := ⟨h, a0, a11, by linarith, bε⟩
  refine near_joint h a0 a11 (by linarith) bε ?_
  by_cases c : a + 2 * ε ≤ b
  · by_cases c' : b ≤ 2 * a + 5 * ε
    · exact Or.inr (Or.inl ⟨hQ, c, c'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨not_design S hQ, not_le.1 c'⟩))
  · rw [not_le] at c
    rcases ε0.lt_or_eq with e | e
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- **Every near-equal game with `0 < a ≤ 1/15`, `ε ≤ a/25`, `2a + 5ε < b ≤ 1/2 - ε` is
solvable**: all 1024 systems of strong triples. -/
theorem near_all (h : Near v a b ε) (a0 : 0 < a) (a15 : a ≤ 1 / 15) (ε25 : ε ≤ a / 25)
    (b1 : 2 * a + 5 * ε < b) (bε : b + ε ≤ 1 / 2) : Solvable v := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h.pairs {0, 1} (by decide))
  have S : Setting v a b ε := ⟨h, a0, by linarith, by linarith, bε⟩
  by_cases D : Design v
  · by_cases b5 : b ≤ 1 / 2 - a - 5 * ε
    · exact VNM.Type13.solvable ⟨S, a15, ε25, b1, b5⟩ D
    · rw [not_le] at b5
      exact near_large_all S (by linarith) (by linarith)
  · by_cases b2 : b ≤ 1 / 2 - a - 2 * ε
    · exact byU S ε25 b1 b2 D
    · rw [not_le] at b2
      exact near_large S (by linarith) (by linarith) D

/-! ## Member for Theorem U -/

/-- `VNM.Large.member`'s system (strong iff the triple contains player `0`), with `b = 3/20`. -/
def tw (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then 1
  else if S.card = 3 then (if 0 ∈ S then 17 else 3)
  else if S.card = 4 then 19
  else 20

noncomputable def member : Finset (Fin 6) → ℝ := fun S => (tw S : ℝ) / 20

set_option maxRecDepth 100000 in
lemma tw_add : ∀ S U : Finset (Fin 6), Disjoint S U → tw S + tw U ≤ tw (S ∪ U) := by decide

set_option maxRecDepth 100000 in
lemma tw_compl : ∀ S : Finset (Fin 6), tw S + tw Sᶜ = tw univ := by decide

/-- `a = 1/20`, `b = 3/20`: here `3a/2 < b < 4a`. -/
lemma member_setting : Setting member (1 / 20) (3 / 20) 0 := by
  have val : ∀ (S : Finset (Fin 6)) (n : ℕ), tw S = n → member S = n / 20 :=
    fun S n h => by unfold member; rw [h]
  refine ⟨⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · by_cases z : (0 : Fin 6) ∈ S
    · rw [val S 17 (by unfold tw; rw [k, if_pos z]; rfl)]
      right; norm_num
    · rw [val S 3 (by unfold tw; rw [k, if_neg z]; rfl)]
      left; norm_num

lemma member_not_design : ¬ Design member := by
  intro D
  have h := D 0 1 (by decide)
  have sub : ({2, 3, 4} : Finset (Fin 6)) ⊆
      univ.filter fun t => t ≠ 0 ∧ t ≠ 1 ∧ St member {0, 1, t} := by
    intro t ht
    have : ∀ t ∈ ({2, 3, 4} : Finset (Fin 6)), t ≠ 0 ∧ t ≠ 1 ∧ tw {0, 1, t} = 17 := by decide
    obtain ⟨t0, t1, e⟩ := this t ht
    refine mem_filter.2 ⟨mem_univ _, t0, t1, Or.inl ?_⟩
    unfold member
    rw [e]; norm_num
  have := card_le_card sub
  have c : ({2, 3, 4} : Finset (Fin 6)).card = 3 := by decide
  unfold sdeg at h
  omega

theorem member_solvable : Solvable member :=
  byU member_setting (by norm_num) (by norm_num) (by norm_num) member_not_design

end VNM.Joint

#print axioms VNM.Joint.byU
#print axioms VNM.Joint.near_joint
#print axioms VNM.Joint.withQ
#print axioms VNM.Joint.near_all
#print axioms VNM.Joint.member_solvable
