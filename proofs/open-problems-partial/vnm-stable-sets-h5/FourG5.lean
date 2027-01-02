import FourP5
import TypeG5

/-!
# The four-cycle with `sigma > 0`: external side ([41])

Bad triples of `h`: `hab` (the largest), `hac`, `hbd`, `hcd`, with `E_ac + E_bd > E_ab`.
Pieces: `U`, `G1`, `G2`, `G3c`, `G4`, the face `F`, the lower pieces of type P with `sigma > 0`, and `Z`.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace FG

/-- The bad triples of `h` form the four-cycle `ab, ac, bd, cd` with `E_ac + E_bd > E_ab`. -/
structure FourG (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bab : 0 < Ex v h {h, a, b}
  bac : 0 < Ex v h {h, a, c}
  bbd : 0 < Ex v h {h, b, d}
  bcd : 0 < Ex v h {h, c, d}
  le1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  le2 : Ex v h {h, b, d} ≤ Ex v h {h, a, c}
  sig : Ex v h {h, a, b} < Ex v h {h, a, c} + Ex v h {h, b, d}
  lecd : Ex v h {h, c, d} ≤ Ex v h {h, a, b}
  only : ∀ U ∈ tri h, 0 < Ex v h U →
    U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, b, d} ∨ U = {h, c, d}

/-- The game with `v(hcd)` lowered until `hcd` has excess zero. -/
noncomputable def cut (v : Finset (Fin 5) → ℝ) (h c d : Fin 5) : Finset (Fin 5) → ℝ :=
  fun S => if S = {h, c, d} then v {h, c} + v {h, d} - lv v h else v S

section
variable {h a b c d : Fin 5}

theorem cut_ne {S : Finset (Fin 5)} (q : S ≠ {h, c, d}) : cut v h c d S = v S := if_neg q

theorem ex_cd (n : [h, c, d].Nodup) :
    Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h := by
  unfold Ex; rw [X_triple h c d n]

theorem card_cd (n : [h, a, b, c, d].Nodup) : ({h, c, d} : Finset (Fin 5)).card = 3 := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨-, -, hc, hd⟩, -, -, cd⟩ := n
  exact Finset.card_eq_three.2 ⟨h, c, d, hc, hd, cd, rfl⟩

theorem cut_card (n : [h, a, b, c, d].Nodup) {S : Finset (Fin 5)} (q : S.card ≠ 3) :
    cut v h c d S = v S := cut_ne (fun e => q (e ▸ card_cd n))

theorem cut_pair (n : [h, a, b, c, d].Nodup) {p q : Fin 5} (pq : p ≠ q) :
    cut v h c d {p, q} = v {p, q} := cut_card n (by rw [Finset.card_pair pq]; decide)

/-- `hst` other than `hcd`: `s` or `t` lies in `{a, b}`. -/
theorem cut_tri (n : [h, a, b, c, d].Nodup) {s : Fin 5} (sh : s ≠ h) (sc : s ≠ c) (sd : s ≠ d)
    {S : Finset (Fin 5)} (m : s ∈ S) : cut v h c d S = v S := by
  refine cut_ne (fun e => ?_)
  rw [e] at m
  simp [sh, sc, sd] at m

theorem cut_le (T : FourG v h a b c d) (S : Finset (Fin 5)) : cut v h c d S ≤ v S := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, -, hc, hd⟩, -, -, cd⟩ := n0
  by_cases q : S = {h, c, d}
  · rw [q, cut, if_pos rfl]
    have := T.bcd
    rw [ex_cd (by simp [hc, hd, cd])] at this
    linarith
  · rw [cut_ne q]

structure TNums (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  D : Ex v h {h, a, b} = 3 * (lv v h - fv v h)
  g2 : 2 * lv v h = v {h, c} + v {h, d} + v {h, a, b} - 1
  g0 : 0 ≤ lv v h

theorem tnums (H : Game v) (T : FourG v h a b c d) : TNums v h a b c d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have D := worst_excess h _ (tri_mem h a b nab) (fun U hU => by
    by_cases q : 0 < Ex v h U
    · rcases T.only U hU q with r | r | r | r
      · rw [r]
      · rw [r]; exact T.le1
      · rw [r]; exact T.le2.trans T.le1
      · rw [r]; exact T.lecd
    · exact le_trans (not_lt.1 q) T.bab.le) T.bab
  have f := three_f (v := v) n
  have N := zn H n
  have Eab := N.Eab
  refine ⟨D, by rw [Eab] at D; linarith, N.g0⟩

theorem cut_game (H : Game v) (T : FourG v h a b c d) : Game (cut v h c d) := by
  have n := T.nodup
  have N := tnums H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have c3 := card_cd n
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  refine
    { univ := by rw [cut_card n (by simp)]; exact H.univ
      single := fun i => by rw [cut_card n (by simp)]; exact H.single i
      two := fun S q => by rw [cut_card n (by omega)]; exact H.two S q
      three := fun S q => ?_
      four := fun S q => by rw [cut_card n (by omega)]; exact H.four S q
      empty := by rw [cut_card n (by simp)]; exact H.empty }
  by_cases e : S = {h, c, d}
  · have t := (t_bounds H nab).2
    have hi := (H.three _ c3).2
    have g2 := N.g2
    have g0 := N.g0
    have r := T.bcd
    rw [ex_cd ncd] at r
    rw [e, cut, if_pos rfl]
    constructor <;> linarith
  · rw [cut_ne e]; exact H.three S q

theorem cut_lv (H : Game v) (T : FourG v h a b c d) : lv (cut v h c d) h = lv v h := by
  have n := T.nodup
  have N := tnums H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have pr : ∀ j ∈ Finset.univ.erase h, cut v h c d {h, j} = v {h, j} := fun j hj =>
    cut_pair n (Finset.ne_of_mem_erase hj).symm
  have sum : ∑ j ∈ Finset.univ.erase h, cut v h c d {h, j}
      = ∑ j ∈ Finset.univ.erase h, v {h, j} := Finset.sum_congr rfl pr
  apply le_antisymm
  · refine lv_le h _ ⟨by rw [sum]; exact (lev_lv h).1, fun x y hx hy xy => ?_⟩
    rw [cut_pair n hx.symm, cut_pair n hy.symm]
    have l := (lev_lv (v := v) h).2 x y hx hy xy
    have := cut_le T (Finset.univ \ {x, y})
    linarith
  · have l := (lev_lv (v := cut v h c d) h).2 c d (Ne.symm hc) (Ne.symm hd) cd
    have e : (Finset.univ \ {c, d} : Finset (Fin 5)) = {h, a, b} := by
      have u := univ5 n
      rw [u]
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨r | r | r | r | r, q⟩
        · exact Or.inl r
        · exact Or.inr (Or.inl r)
        · exact Or.inr (Or.inr r)
        · exact absurd (Or.inl r) q
        · exact absurd (Or.inr r) q
      · rintro (r | r | r) <;> subst r
        · exact ⟨Or.inl rfl, by simp [hc, hd]⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp [ac, ad]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [bc, bd]⟩
    rw [e, cut_pair n hc, cut_pair n hd, cut_tri n (Ne.symm ha) ac ad (by simp)] at l
    have g2 := N.g2
    linarith

theorem cut_ex (H : Game v) (T : FourG v h a b c d) {U : Finset (Fin 5)} (q : U ≠ {h, c, d}) :
    Ex (cut v h c d) h U = Ex v h U := by
  have n := T.nodup
  unfold Ex X
  rw [cut_lv H T, cut_ne q]
  congr 2
  exact Finset.sum_congr rfl fun j hj => cut_pair n (Finset.ne_of_mem_erase hj).symm

theorem cut_ex_cd (H : Game v) (T : FourG v h a b c d) : Ex (cut v h c d) h {h, c, d} = 0 := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, -, hc, hd⟩, -, -, cd⟩ := n0
  rw [ex_cd (by simp [hc, hd, cd]), cut_lv H T, cut_pair n hc, cut_pair n hd, cut, if_pos rfl]
  ring

/-- `hab`, `hac`, `hbc` keep their excess. -/
theorem cut_exs (H : Game v) (T : FourG v h a b c d) :
    Ex (cut v h c d) h {h, a, b} = Ex v h {h, a, b} ∧
      Ex (cut v h c d) h {h, a, c} = Ex v h {h, a, c} ∧
      Ex (cut v h c d) h {h, b, d} = Ex v h {h, b, d} := by
  have n := T.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  have ne : ∀ (S : Finset (Fin 5)) (s : Fin 5), s ∈ S → s ≠ h → s ≠ c → s ≠ d → S ≠ {h, c, d} := by
    intro S s m x y z e
    rw [e] at m
    simp [x, y, z] at m
  exact ⟨cut_ex H T (ne _ a (by simp) (Ne.symm ha) ac ad), cut_ex H T (ne _ a (by simp) (Ne.symm ha) ac ad),
    cut_ex H T (ne _ b (by simp) (Ne.symm hb) bc bd)⟩

theorem cut_bad (H : Game v) (T : FourG v h a b c d) : PG.BadG (cut v h c d) h a b c d := by
  obtain ⟨e1, e2, e3⟩ := cut_exs H T
  refine ⟨T.nodup, e1 ▸ T.bab, e2 ▸ T.bac, e3 ▸ T.bbd, by rw [e1, e2]; exact T.le1,
    by rw [e2, e3]; exact T.le2, by rw [e1, e2, e3]; exact T.sig, fun U hU q => ?_⟩
  have ncd : U ≠ {h, c, d} := fun e => by
    rw [e, cut_ex_cd H T] at q; exact lt_irrefl _ q
  rw [cut_ex H T ncd] at q
  rcases T.only U hU q with r | r | r | r
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr r)
  · exact absurd r ncd

theorem cut_imp (T : FourG v h a b c d) :
    VNM.imputations (cut v h c d) = VNM.imputations v := by
  have n := T.nodup
  have e1 : cut v h c d Finset.univ = v Finset.univ := cut_card n (by simp)
  have e2 : ∀ i, cut v h c d {i} = v {i} := fun i => cut_card n (by simp)
  ext x
  simp only [VNM.imputations, Set.mem_setOf_eq, e1, e2]

theorem cut_dom (T : FourG v h a b c d) {x z : Fin 5 → ℝ}
    (q : VNM.Dominates (cut v h c d) x z) : VNM.Dominates v x z := by
  obtain ⟨S, ne, le, gt⟩ := q
  exact ⟨S, ne, le.trans (cut_le T S), gt⟩

theorem cut_Low (H : Game v) (T : FourG v h a b c d) :
    PG.Low (cut v h c d) h a b c d = PG.Low v h a b c d := by
  have n := T.nodup
  obtain ⟨e1, e2, e3⟩ := cut_exs H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, -⟩ := n0
  unfold PG.Low
  rw [cut_imp T, e1, e2, e3, cut_lv H T, cut_pair n ha, cut_pair n hb, cut_pair n hc,
    cut_pair n hd]

theorem cut_arm (T : FourG v h a b c d) {t : ℝ} (q : Arm v h t) : Arm (cut v h c d) h t := by
  intro u uh
  rw [cut_pair T.nodup (Ne.symm uh), cut_card T.nodup (by simp)]
  exact q u uh

end

end FG

namespace PG

theorem lowerG (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ Low v h a b c d, VNM.Dominates v x z := by
  intro z hz zK nl
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have P := par T
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  have zg : z h < lv v h := not_le.1 fun q => nl ((lev_lv h).mono q)
  obtain ⟨m, hm⟩ : ∃ w, w = lv v h - z h := ⟨_, rfl⟩
  have m0 : 0 < m := by linarith
  have mg : m ≤ lv v h := by linarith [z0 h]
  obtain ⟨ta, hta⟩ : ∃ w, w = z a - v {h, a} + lv v h := ⟨_, rfl⟩
  obtain ⟨tb, htb⟩ : ∃ w, w = z b - v {h, b} + lv v h := ⟨_, rfl⟩
  obtain ⟨tc, htc⟩ : ∃ w, w = z c - v {h, c} + lv v h := ⟨_, rfl⟩
  obtain ⟨td, htd⟩ : ∃ w, w = z d - v {h, d} + lv v h := ⟨_, rfl⟩
  have total : ta + tb + tc + td = Ex v h {h, a, b} + m := by
    have := F.f3
    have := F.dD
    linarith
  by_contra nd
  apply zK
  refine ⟨hz, m, ta, tb, tc, td, mg, ?_, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩
  have no : ∀ x, x ∈ Low v h a b c d → VNM.Dominates v x z → False :=
    fun x q r => nd ⟨x, q, r⟩
  have x_ab : v {h, a, b} = v {h, a} + v {h, b} - lv v h + Ex v h {h, a, b} := by
    have := F.Eab; linarith
  have x_ac : v {h, a, c} = v {h, a} + v {h, c} - lv v h + Ex v h {h, a, c} := by
    have := F.Eac; linarith
  have x_bd : v {h, b, d} = v {h, b} + v {h, d} - lv v h + Ex v h {h, b, d} := by
    have := F.Ebd; linarith
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
  have src : ∀ k ja jb jc jd : ℝ, k < m →
      InG (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) k ja jb jc jd →
      ∃ x ∈ Low v h a b c d, x h = lv v h - k ∧
        x a = v {h, a} - lv v h + ja ∧ x b = v {h, b} - lv v h + jb ∧
        x c = v {h, c} - lv v h + jc ∧ x d = v {h, d} - lv v h + jd := by
    intro k ja jb jc jd km I
    obtain ⟨x, mx, r⟩ := mkL H T k ja jb jc jd (by linarith) I
    exact ⟨x, mx, r⟩
  have pairD : ∀ (j : Fin 5) (x : Fin 5 → ℝ) (k y : ℝ), h ≠ j →
      x ∈ Low v h a b c d → k < m → x h = lv v h - k →
      x j = v {h, j} - lv v h + y → y ≤ k → z j - v {h, j} + lv v h < y → False := by
    intro j x k y hj mx km f1 fj yk yz
    exact no x mx (dom_pair hj (by rw [f1, fj]; linarith) (by rw [f1]; linarith)
      (by rw [fj]; linarith))
  refine core_L P m0 total
    { T := fun k ja jb jc jd I km l1 l2 l3 => ?_, S := fun k ja jb jc jd I km l1 l2 l3 => ?_,
      R := fun k ja jb jc jd I km l1 l2 l3 => ?_, pa := fun k ja jb jc jd I km l1 l2 => ?_,
      pb := fun k ja jb jc jd I km l1 l2 => ?_, pc := fun k ja jb jc jd I km l1 l2 => ?_,
      pd := fun k ja jb jc jd I km l1 l2 => ?_ }
  · obtain ⟨x, mx, f1, f2, f3, -⟩ := src k ja jb jc jd km I
    exact no x mx (dom_triple nab (by rw [f1, f2, f3]; linarith) (by rw [f1]; linarith)
      (by rw [f2]; linarith) (by rw [f3]; linarith))
  · obtain ⟨x, mx, f1, f2, -, f4, -⟩ := src k ja jb jc jd km I
    exact no x mx (dom_triple nac (by rw [f1, f2, f4]; linarith) (by rw [f1]; linarith)
      (by rw [f2]; linarith) (by rw [f4]; linarith))
  · obtain ⟨x, mx, f1, -, f3, -, f5⟩ := src k ja jb jc jd km I
    exact no x mx (dom_triple nbd (by rw [f1, f3, f5]; linarith) (by rw [f1]; linarith)
      (by rw [f3]; linarith) (by rw [f5]; linarith))
  · obtain ⟨x, mx, f1, f2, -⟩ := src k ja jb jc jd km I
    exact pairD a x k ja ha mx km f1 f2 l2 (by linarith)
  · obtain ⟨x, mx, f1, -, f3, -⟩ := src k ja jb jc jd km I
    exact pairD b x k jb hb mx km f1 f3 l2 (by linarith)
  · obtain ⟨x, mx, f1, -, -, f4, -⟩ := src k ja jb jc jd km I
    exact pairD c x k jc hc mx km f1 f4 l2 (by linarith)
  · obtain ⟨x, mx, f1, -, -, -, f5⟩ := src k ja jb jc jd km I
    exact pairD d x k jd hd mx km f1 f5 l2 (by linarith)


end PG

namespace FG

open PG

structure ZData4 (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) (κ : ℝ) : Prop where
  nodup : [h, a, b, c, d].Nodup
  D : Ex v h {h, a, b} = 3 * (lv v h - fv v h)
  r0 : 0 < Ex v h {h, c, d}
  rD : Ex v h {h, c, d} ≤ Ex v h {h, a, b}
  acD : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  adD : Ex v h {h, a, d} ≤ Ex v h {h, a, b}
  bcD : Ex v h {h, b, c} ≤ Ex v h {h, a, b}
  bdD : Ex v h {h, b, d} ≤ Ex v h {h, a, b}
  sa : Ex v h {h, a, c} + Ex v h {h, a, d} ≤ 0
  sb : Ex v h {h, b, c} + Ex v h {h, b, d} ≤ 0
  sc : Ex v h {h, a, c} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} - Ex v h {h, c, d}
  sd : Ex v h {h, a, d} + Ex v h {h, b, d} ≤ Ex v h {h, a, b} - Ex v h {h, c, d}
  X1 : Ex v h {h, a, c} + Ex v h {h, b, d} ≤ Ex v h {h, a, b} + κ
  X2 : Ex v h {h, a, d} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} + κ

theorem ZData4.swap_ab {h a b c d : Fin 5} {κ : ℝ} (Z : ZData4 v h a b c d κ) : ZData4 v h b a c d κ := by
  have e : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  have n := Z.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  refine ⟨by simp [ha, hb, hc, hd, Ne.symm ab, ac, ad, bc, bd, cd], ?_, Z.r0, ?_, ?_, ?_, ?_, ?_,
    Z.sb, Z.sa, ?_, ?_, ?_, ?_⟩
  all_goals rw [e]
  exacts [Z.D, Z.rD, Z.bcD, Z.bdD, Z.acD, Z.adD, by linarith [Z.sc], by linarith [Z.sd],
    by linarith [Z.X2], by linarith [Z.X1]]

theorem ZData4.swap_cd {h a b c d : Fin 5} {κ : ℝ} (Z : ZData4 v h a b c d κ) : ZData4 v h a b d c κ := by
  have e : ({h, d, c} : Finset (Fin 5)) = {h, c, d} := by rw [Finset.pair_comm]
  have n := Z.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  refine ⟨by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, Ne.symm cd], Z.D, ?_, ?_, Z.adD, Z.acD,
    Z.bdD, Z.bcD, by linarith [Z.sa], by linarith [Z.sb], ?_, ?_, Z.X2, Z.X1⟩
  all_goals rw [e]
  exacts [Z.r0, Z.rD, Z.sd, Z.sc]

/-- A point of `Z` from `k = x_h - g`, `ra = rho_a`, `rc = rho_c`. -/
theorem mem_Z4 (H : Game v) {h a b c d : Fin 5} {κ : ℝ} (Z : ZData4 v h a b c d κ) (k ra rc : ℝ)
    (k0 : 0 ≤ k) (kr : k ≤ Ex v h {h, c, d}) (ra0 : 0 ≤ ra)
    (raD : ra ≤ Ex v h {h, a, b} + k) (rc0 : 0 ≤ rc) (rck : rc ≤ 2 * k)
    (ac : Ex v h {h, a, c} + k ≤ ra + rc) (ad : Ex v h {h, a, d} + k ≤ ra + (2 * k - rc))
    (bc : Ex v h {h, b, c} + k ≤ Ex v h {h, a, b} + k - ra + rc)
    (bd : Ex v h {h, b, d} + k ≤ Ex v h {h, a, b} + k - ra + (2 * k - rc)) :
    ∃ x ∈ ZK v h a b c d, x h = lv v h + k ∧ x a = v {h, a} + ra - (lv v h + k) ∧
      x b = v {h, b} + (Ex v h {h, a, b} + k - ra) - (lv v h + k) ∧
      x c = v {h, c} + rc - (lv v h + k) ∧ x d = v {h, d} + (2 * k - rc) - (lv v h + k) := by
  have n := Z.nodup
  have N := zn H n
  have room := N.room
  have g0 := N.g0
  have D := Z.D
  have Eab := N.Eab
  have Eac := N.Eac
  have Ead := N.Ead
  have Ebc := N.Ebc
  have Ebd := N.Ebd
  have f := N.f
  have wa := N.wa
  have wb := N.wb
  have wc := N.wc
  have wd := N.wd
  obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n (lv v h + k) (v {h, a} + ra - (lv v h + k))
    (v {h, b} + (Ex v h {h, a, b} + k - ra) - (lv v h + k)) (v {h, c} + rc - (lv v h + k))
    (v {h, d} + (2 * k - rc) - (lv v h + k))
  refine ⟨_, ⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith) (by rw [e1]; linarith)
    (by rw [e2]; linarith) (by rw [e3]; linarith) (by rw [e4]; linarith) (by rw [e5]; linarith),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, e1, e2, e3, e4, e5⟩
  all_goals simp only [e1, e2, e3, e4, e5]
  all_goals linarith

/-- 30.1 (iii), the violated row `hac`. -/
theorem Z_mixed4 (H : Game v) {h a b c d : Fin 5} {κ : ℝ} (Z : ZData4 v h a b c d κ) (z : Fin 5 → ℝ)
    (k0 : lv v h ≤ z h) (kr : z h < lv v h + Ex v h {h, c, d})
    (pc : v {h, c} ≤ z h + z c) (pa : v {h, a} ≤ z h + z a)
    (sab : (z h + z a - v {h, a}) + (z h + z b - v {h, b}) = Ex v h {h, a, b} + (z h - lv v h))
    (low : Ex v h {h, a, c} - (z h - lv v h) ≤ z h + z a - v {h, a})
    (vio : z h + z a + z c < v {h, a, c}) (kk : κ ≤ z h - lv v h) :
    ∃ x ∈ ZK v h a b c d, VNM.Dominates v x z := by
  have n := Z.nodup
  have N := zn H n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have acD := Z.acD
  have D := Z.D
  have rD := Z.rD
  have sa := Z.sa
  have sc := Z.sc
  have X1 := Z.X1
  have Eab := N.Eab
  have Eac := N.Eac
  obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ lv v h + Ex v h {h, c, d} - z h ∧
      m ≤ v {h, a, c} - z h - z a - z c :=
    ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨x, xm, e1, e2, e3, e4, e5⟩ := mem_Z4 H Z (z h - lv v h + m / 4)
    (z h + z a - v {h, a} + 2 * (m / 4))
    ((z h - lv v h + m / 4) + Ex v h {h, a, c} - (z h + z a - v {h, a} + 2 * (m / 4)))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨x, xm, dom_triple (p := h) (q := a) (r := c) (by simp [ha, hc, ac]) ?_ ?_ ?_ ?_⟩
  all_goals simp only [e1, e2, e4]
  all_goals linarith

/-- 30.1: all pairs `hj` held, `g <= z_h < g + E_cd` and `sig_i >= E_ij - k0` for the mixed
triples. Then a point of `Z` dominates `z`, or `z` is in `Z`. -/
theorem Z_upper4 (H : Game v) {h a b c d : Fin 5} {κ : ℝ} (Z : ZData4 v h a b c d κ) (z : Fin 5 → ℝ)
    (hz : z ∈ VNM.imputations v) (zK : z ∉ ZK v h a b c d)
    (k0 : lv v h ≤ z h) (kr : z h < lv v h + Ex v h {h, c, d})
    (pa : v {h, a} ≤ z h + z a) (pb : v {h, b} ≤ z h + z b)
    (pc : v {h, c} ≤ z h + z c) (pd : v {h, d} ≤ z h + z d)
    (lac : Ex v h {h, a, c} - (z h - lv v h) ≤ z h + z a - v {h, a})
    (lad : Ex v h {h, a, d} - (z h - lv v h) ≤ z h + z a - v {h, a})
    (lbc : Ex v h {h, b, c} - (z h - lv v h) ≤ z h + z b - v {h, b})
    (lbd : Ex v h {h, b, d} - (z h - lv v h) ≤ z h + z b - v {h, b})
    (kk : κ ≤ z h - lv v h) :
    ∃ x ∈ ZK v h a b c d, VNM.Dominates v x z := by
  have n := Z.nodup
  have N := zn H n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have D := Z.D
  have rD := Z.rD
  have r0 := Z.r0
  have acD := Z.acD
  have adD := Z.adD
  have bcD := Z.bcD
  have bdD := Z.bdD
  have sa := Z.sa
  have sb := Z.sb
  have sc := Z.sc
  have sd := Z.sd
  have X1 := Z.X1
  have X2 := Z.X2
  have Eab := N.Eab
  have Ecd := N.Ecd
  have f := N.f
  have s1 : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  rcases lt_trichotomy ((z h + z a - v {h, a}) + (z h + z b - v {h, b}))
    (Ex v h {h, a, b} + (z h - lv v h)) with lt | eq | gt
  · obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ lv v h + Ex v h {h, c, d} - z h ∧
        m ≤ Ex v h {h, a, b} + (z h - lv v h)
          - ((z h + z a - v {h, a}) + (z h + z b - v {h, b})) :=
      ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨k, hk⟩ : ∃ w, w = z h - lv v h + m / 4 := ⟨_, rfl⟩
    obtain ⟨ra, hra⟩ : ∃ w, w = z h + z a - v {h, a} + 2 * (m / 4) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ w, w = max 0 (max (k + Ex v h {h, a, c} - ra)
        (k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - ra))) := ⟨_, rfl⟩
    have s0 : 0 ≤ s := hs ▸ le_max_left _ _
    have s1' : k + Ex v h {h, a, c} - ra ≤ s := hs ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have s2' : k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - ra) ≤ s :=
      hs ▸ le_trans (le_max_right _ _) (le_max_right _ _)
    have U : ∀ u : ℝ, 0 ≤ u → k + Ex v h {h, a, c} - ra ≤ u →
        k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - ra) ≤ u → s ≤ u := fun u a1 a2 a3 =>
      hs ▸ max_le a1 (max_le a2 a3)
    have u1 : s ≤ 2 * k := U _ (by linarith) (by linarith) (by linarith)
    have u2 : s ≤ k + ra - Ex v h {h, a, d} := U _ (by linarith) (by linarith) (by linarith)
    have u3 : s ≤ k + (Ex v h {h, a, b} + k - ra) - Ex v h {h, b, d} :=
      U _ (by linarith) (by linarith) (by linarith)
    obtain ⟨x, xm, e1, e2, e3, -, -⟩ := mem_Z4 H Z k ra s
      (by linarith) (by linarith) (by linarith) (by linarith) s0 u1
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨x, xm, dom_triple (p := h) (q := a) (r := b) (by simp [ha, hb, ab]) ?_ ?_ ?_ ?_⟩
    all_goals simp only [e1, e2, e3]
    all_goals linarith
  · by_cases hac : v {h, a, c} ≤ z h + z a + z c
    swap
    · exact Z_mixed4 H Z z k0 kr pc pa eq lac (not_le.1 hac) kk
    have ecd : ({h, d, c} : Finset (Fin 5)) = {h, c, d} := by rw [Finset.pair_comm]
    have eab : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
    by_cases had : v {h, a, d} ≤ z h + z a + z d
    swap
    · obtain ⟨x, xm, xd⟩ := Z_mixed4 H Z.swap_cd z k0 (by rw [ecd]; exact kr) pd pa eq lad
        (not_le.1 had) kk
      exact ⟨x, ZK_swap_cd (v := v) h a b c d ▸ xm, xd⟩
    by_cases hbc : v {h, b, c} ≤ z h + z b + z c
    swap
    · obtain ⟨x, xm, xd⟩ := Z_mixed4 H Z.swap_ab z k0 kr pc pb (by rw [eab]; linarith) lbc
        (not_le.1 hbc) kk
      exact ⟨x, ZK_swap_ab (v := v) h a b c d ▸ xm, xd⟩
    by_cases hbd : v {h, b, d} ≤ z h + z b + z d
    swap
    · obtain ⟨x, xm, xd⟩ := Z_mixed4 H Z.swap_ab.swap_cd z k0 (by rw [ecd]; exact kr) pd pb
        (by rw [eab]; linarith) lbd (not_le.1 hbd) kk
      refine ⟨x, ?_, xd⟩
      rw [ZK_swap_cd, ZK_swap_ab] at xm
      exact xm
    exact absurd ⟨hz, k0, kr.le, pa, pb, pc, pd, by linarith, hac, had, hbc, hbd⟩ zK
  · obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ lv v h + Ex v h {h, c, d} - z h ∧
        m ≤ 2 * (z h - lv v h) - ((z h + z c - v {h, c}) + (z h + z d - v {h, d})) :=
      ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨e, he⟩ : ∃ w : ℝ, w = m / 8 := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ w, w = z h - lv v h + e := ⟨_, rfl⟩
    obtain ⟨tc, htc⟩ : ∃ w, w = z h + z c - v {h, c} + 2 * e := ⟨_, rfl⟩
    obtain ⟨td, htd⟩ : ∃ w, w = z h + z d - v {h, d} + 2 * e := ⟨_, rfl⟩
    obtain ⟨na, hna⟩ : ∃ w, w = max 0 (max (Ex v h {h, a, c} - k + td)
        (Ex v h {h, a, d} - k + tc)) := ⟨_, rfl⟩
    obtain ⟨nb, hnb⟩ : ∃ w, w = max 0 (max (Ex v h {h, b, c} - k + td)
        (Ex v h {h, b, d} - k + tc)) := ⟨_, rfl⟩
    have na0 : 0 ≤ na := hna ▸ le_max_left _ _
    have na1 : Ex v h {h, a, c} - k + td ≤ na :=
      hna ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have na2 : Ex v h {h, a, d} - k + tc ≤ na :=
      hna ▸ le_trans (le_max_right _ _) (le_max_right _ _)
    have nb0 : 0 ≤ nb := hnb ▸ le_max_left _ _
    have nb1 : Ex v h {h, b, c} - k + td ≤ nb :=
      hnb ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have nb2 : Ex v h {h, b, d} - k + tc ≤ nb :=
      hnb ▸ le_trans (le_max_right _ _) (le_max_right _ _)
    have sum : na + nb ≤ Ex v h {h, a, b} + k := by
      have ca : na = 0 ∨ na = Ex v h {h, a, c} - k + td ∨ na = Ex v h {h, a, d} - k + tc := by
        rw [hna]
        rcases max_choice (0:ℝ) (max (Ex v h {h, a, c} - k + td) (Ex v h {h, a, d} - k + tc))
          with q | q <;> rw [q]
        · exact Or.inl rfl
        rcases max_choice (Ex v h {h, a, c} - k + td) (Ex v h {h, a, d} - k + tc) with r | r
        exacts [Or.inr (Or.inl r), Or.inr (Or.inr r)]
      have cb : nb = 0 ∨ nb = Ex v h {h, b, c} - k + td ∨ nb = Ex v h {h, b, d} - k + tc := by
        rw [hnb]
        rcases max_choice (0:ℝ) (max (Ex v h {h, b, c} - k + td) (Ex v h {h, b, d} - k + tc))
          with q | q <;> rw [q]
        · exact Or.inl rfl
        rcases max_choice (Ex v h {h, b, c} - k + td) (Ex v h {h, b, d} - k + tc) with r | r
        exacts [Or.inr (Or.inl r), Or.inr (Or.inr r)]
      rcases ca with p | p | p <;> rcases cb with q | q | q <;> rw [p, q] <;> linarith
    obtain ⟨s, hs⟩ : ∃ w, w = max tc (max 0 (max (k + Ex v h {h, a, c} - na)
        (k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - na)))) := ⟨_, rfl⟩
    have s0 : tc ≤ s := hs ▸ le_max_left _ _
    have s0' : 0 ≤ s := hs ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have s1' : k + Ex v h {h, a, c} - na ≤ s :=
      hs ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have s2' : k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - na) ≤ s :=
      hs ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    have U : ∀ u : ℝ, tc ≤ u → 0 ≤ u → k + Ex v h {h, a, c} - na ≤ u →
        k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - na) ≤ u → s ≤ u := fun u a0 a1 a2 a3 =>
      hs ▸ max_le a0 (max_le a1 (max_le a2 a3))
    have tc0 : 0 ≤ tc := by linarith
    have td0 : 0 ≤ td := by linarith
    have u0 : s ≤ 2 * k - td := U _ (by linarith) (by linarith) (by linarith) (by linarith)
    have u2 : s ≤ k + na - Ex v h {h, a, d} :=
      U _ (by linarith) (by linarith) (by linarith) (by linarith)
    have u3 : s ≤ k + (Ex v h {h, a, b} + k - na) - Ex v h {h, b, d} :=
      U _ (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨x, xm, e1, -, -, e4, e5⟩ := mem_Z4 H Z k na s
      (by linarith) (by linarith) na0 (by linarith) s0' (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨x, xm, dom_triple (p := h) (q := c) (r := d) (by simp [hc, hd, cd]) ?_ ?_ ?_ ?_⟩
    all_goals simp only [e1, e4, e5]
    all_goals linarith

/-- The face `F` of `G3` on which `ga + de = 2 k`. -/
def InF (D e e' k al be ga de : ℝ) : Prop :=
  0 ≤ k ∧ k ≤ e + e' - D ∧ 0 ≤ ga ∧ ga ≤ 2 * k ∧ ga ≤ e + k ∧ al = e + k - ga ∧ be = D - e + ga ∧
    de = 2 * k - ga

def InUp4 (D e e' r k al be ga de : ℝ) : Prop :=
  PG.InUp D e e' r k al be ga de ∨ InF D e e' k al be ga de

/-- The upper pieces of the four-cycle with `sigma > 0`: `U`, `G1`, `G2`, `G3c`, `G4` and `F`. -/
def Upp4 (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ ∃ k al be ga de : ℝ,
    InUp4 (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
      k al be ga de ∧
    x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
    x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
    x d = v {h, d} - (lv v h + k) + de}

theorem factsG (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d) : PG.Facts v h a b c d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, -⟩ := n0
  have F := PG.facts (cut_game H T) (cut_bad H T)
  obtain ⟨e1, e2, e3⟩ := cut_exs H T
  have l := cut_lv H T
  have pa := cut_pair (v := v) n ha
  have pb := cut_pair (v := v) n hb
  have pc := cut_pair (v := v) n hc
  have pd := cut_pair (v := v) n hd
  have f : fv (cut v h c d) h = fv v h := by
    unfold fv
    rw [Finset.sum_congr rfl fun j hj => cut_pair n (Finset.ne_of_mem_erase hj).symm]
  have nab : (cut v h c d) {h, a, b} = v {h, a, b} :=
    cut_tri n (s := a) (Ne.symm ha) (by simp [List.nodup_cons] at n; tauto)
      (by simp [List.nodup_cons] at n; tauto) (by simp)
  have nac : (cut v h c d) {h, a, c} = v {h, a, c} :=
    cut_tri n (s := a) (Ne.symm ha) (by simp [List.nodup_cons] at n; tauto)
      (by simp [List.nodup_cons] at n; tauto) (by simp)
  have nbd : (cut v h c d) {h, b, d} = v {h, b, d} :=
    cut_tri n (s := b) (Ne.symm hb) (by simp [List.nodup_cons] at n; tauto)
      (by simp [List.nodup_cons] at n; tauto) (by simp)
  exact
    { f3 := by rw [← f, ← pa, ← pb, ← pc, ← pd]; exact F.f3
      dD := by rw [← e1, ← l, ← f]; exact F.dD
      Eab := by rw [← e1, ← nab, ← pa, ← pb, ← l]; exact F.Eab
      Eac := by rw [← e2, ← nac, ← pa, ← pc, ← l]; exact F.Eac
      Ebd := by rw [← e3, ← nbd, ← pb, ← pd, ← l]; exact F.Ebd
      g0 := l ▸ F.g0
      g1 := l ▸ F.g1
      s2 := by rw [← e1, ← l]; exact F.s2
      wa := pa ▸ F.wa
      wb := pb ▸ F.wb
      wc := pc ▸ F.wc
      wd := pd ▸ F.wd }

theorem mk4 (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d) (k al be ga de : ℝ)
    (I : InUp4 (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
      k al be ga de) :
    ∃ x ∈ Upp4 v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
      x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
      x d = v {h, d} - (lv v h + k) + de := by
  have n := T.nodup
  have F := factsG H T
  have nn : 0 ≤ k ∧ 0 ≤ al ∧ 0 ≤ be ∧ 0 ≤ ga ∧ 0 ≤ de ∧ al + be + ga + de =
      Ex v h {h, a, b} + 3 * k ∧ k ≤ Ex v h {h, a, c} := by
    have le1 := T.le1
    have le2 := T.le2
    have e0 := T.bbd
    have e0' := T.bac
    rcases I with I | I
    · obtain ⟨k0, al0, be0, ga0, de0, tot, way⟩ := I
      refine ⟨k0, al0, be0, ga0, de0, tot, ?_⟩
      rcases way with ⟨-, w, -⟩ | ⟨w, -⟩ <;> linarith
    · obtain ⟨k0, ks, g0, g2, g3, ea, eb, ed⟩ := I
      exact ⟨k0, by linarith, by linarith, g0, by linarith, by linarith, by linarith⟩
  obtain ⟨k0, al0, be0, ga0, de0, tot, ke⟩ := nn
  obtain ⟨f1, f2, f3, f4, f5⟩ := pt_vals n (lv v h + k) (v {h, a} - (lv v h + k) + al)
    (v {h, b} - (lv v h + k) + be) (v {h, c} - (lv v h + k) + ga)
    (v {h, d} - (lv v h + k) + de)
  have hi : lv v h + k ≤ 1/4 := by
    have := T.le1; linarith [F.g1, F.s2]
  refine ⟨_, ⟨imp_of H n _ ?_ ?_ ?_ ?_ ?_ ?_, k, al, be, ga, de, I, f1, f2, f3, f4, f5⟩,
    f1, f2, f3, f4, f5⟩
  · rw [f1, f2, f3, f4, f5]
    have := F.f3
    have := F.dD
    linarith
  · rw [f1]; linarith [F.g0]
  · rw [f2]; linarith [F.wa]
  · rw [f3]; linarith [F.wb]
  · rw [f4]; linarith [F.wc]
  · rw [f5]; linarith [F.wd]

set_option maxHeartbeats 2000000 in
theorem b1G (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d)
    (j : Fin 5) (jh : j ≠ h) (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (zj : z h + z j < v {h, j}) (lz : Lev v h (z h))
    (nt' : ¬ ((j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) ∧
        (j = b ∨ j = c → lv v h + Ex v h {h, b, d} ≤ z h))) :
    ∃ x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := factsG H T
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have sg := T.sig
  obtain ⟨D, hD⟩ : ∃ w, w = Ex v h {h, a, b} := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ w, w = Ex v h {h, a, c} := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ w, w = Ex v h {h, b, d} := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ w, w = Ex v h {h, c, d} := ⟨_, rfl⟩
  rw [← hD, ← he] at e1
  rw [← he, ← he'] at e2
  rw [← he'] at e0
  rw [← hD, ← he, ← he'] at sg
  have mk : ∀ k al be ga de : ℝ, InUp4 D e e' r k al be ga de →
      ∃ x ∈ Upp4 v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
        x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
        x d = v {h, d} - (lv v h + k) + de := by
    intro k al be ga de I
    rw [hD, he, he', hr] at I
    exact mk4 H T k al be ga de I
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have L := lv_le h _ lz
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  have jm : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
  have dom : ∀ (x : Fin 5 → ℝ) (k : ℝ), x ∈ Upp4 v h a b c d → x h = lv v h + k →
      x j = v {h, j} - (lv v h + k) → h ≠ j → z h - lv v h < k →
      k < v {h, j} - z j - lv v h →
      ∃ x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d, VNM.Dominates v x z := by
    intro x k mx xh xj hj k1 k2
    exact ⟨x, Or.inl mx, dom_pair hj (by rw [xh, xj]; linarith)
      (by rw [xh]; linarith) (by rw [xj]; linarith)⟩
  have pick : ∀ cap : ℝ, z h - lv v h < cap →
      ∃ k, 0 ≤ k ∧ k < cap ∧ z h - lv v h < k ∧ k < v {h, j} - z j - lv v h := by
    intro cap cl
    obtain ⟨k, k1, k2⟩ := exists_between
      (lt_min cl (show z h - lv v h < v {h, j} - z j - lv v h by linarith))
    exact ⟨k, by linarith, k2.trans_le (min_le_left _ _), k1, k2.trans_le (min_le_right _ _)⟩
  rw [← he, ← he'] at nt'
  rcases jm with rj | rj | rj | rj
  · have low : z h < lv v h + e := by
      refine not_le.1 fun q => nt' ⟨fun _ => q, fun q' => ?_⟩
      rcases q' with q' | q'
      · exact absurd (rj.symm.trans q') ab
      · exact absurd (rj.symm.trans q') ac
    obtain ⟨k, k0, kc, k1, k2⟩ := pick e (by linarith)
    obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * k + (D - e)) / 2 := ⟨_, rfl⟩
    have I : InUp D e e' r k 0 be (be - (D - e)) 0 := by
      refine ⟨k0, le_rfl, by linarith, by linarith, le_rfl, by linarith, ?_⟩
      rcases le_or_gt (e + e' - D) k with s | s
      · refine Or.inl ⟨s, kc.le, by linarith, (max_eq_right (by linarith)).symm,
          (max_eq_left (by linarith)).symm⟩
      · exact Or.inr ⟨s.le, Or.inl ⟨rfl, rfl, by linarith⟩⟩
    obtain ⟨x, mx, xh, xa, -⟩ := mk _ _ _ _ _ (Or.inl I)
    rw [← rj] at xa
    exact dom x k mx xh (by rw [xa]; ring) (rj ▸ ha) k1 k2
  · have low : z h < lv v h + e' := by
      refine not_le.1 fun q => nt' ⟨fun q' => ?_, fun _ => q⟩
      rcases q' with q' | q'
      · exact absurd (q'.symm.trans rj) ab
      · exact absurd (rj.symm.trans q') bd
    obtain ⟨k, k0, kc, k1, k2⟩ := pick e' (by linarith)
    have point : ∃ al ga de : ℝ, InUp D e e' r k al 0 ga de := by
      rcases le_or_gt (e + e' - D) k with s | s
      · refine ⟨(D + 3 * k + (D - e')) / 2, 0, (D + 3 * k + (D - e')) / 2 - (D - e'), k0,
          by linarith, le_rfl, le_rfl, by linarith, by linarith, Or.inl ⟨s, by linarith,
            by linarith, (max_eq_left (by linarith)).symm, (max_eq_right (by linarith)).symm⟩⟩
      rcases le_or_gt (2 * (e + e' - D) - e') k with t | t
      · exact ⟨(D + 3 * k + (D - e')) / 2, 0, (D + 3 * k + (D - e')) / 2 - (D - e'), k0,
          by linarith, le_rfl, le_rfl, by linarith, by linarith, Or.inr ⟨s.le,
            Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩)⟩⟩
      · exact ⟨e + k, 0, D - e + 2 * k, k0, by linarith, le_rfl, le_rfl, by linarith,
          by linarith, Or.inr ⟨s.le, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, by linarith,
            by linarith⟩))⟩⟩
    obtain ⟨al, ga, de, I⟩ := point
    obtain ⟨x, mx, xh, -, xb, -⟩ := mk _ _ _ _ _ (Or.inl I)
    rw [← rj] at xb
    exact dom x k mx xh (by rw [xb]; ring) (rj ▸ hb) k1 k2
  · have low : z h < lv v h + e' := by
      refine not_le.1 fun q => nt' ⟨fun q' => ?_, fun _ => q⟩
      rcases q' with q' | q'
      · exact absurd (q'.symm.trans rj) ac
      · exact absurd (rj.symm.trans q') cd
    obtain ⟨k, k0, kc, k1, k2⟩ := pick e' (by linarith)
    have point : ∃ al be de : ℝ, InUp D e e' r k al be 0 de := by
      rcases le_or_gt (e + e' - D) k with s | s
      · refine ⟨D - e' + 2 * k, e' - k, 2 * k, k0, by linarith, by linarith, le_rfl,
          by linarith, by ring, Or.inl ⟨s, by linarith, by linarith,
            (max_eq_left (by linarith)).symm, ?_⟩⟩
        rw [max_eq_right (by linarith)]; ring
      rcases le_or_gt (2 * (e + e' - D) - e') k with t | t
      · refine ⟨e + k, e' + k - 2 * (e + e' - D), e + e' - D + k, k0, by linarith,
          by linarith, le_rfl, by linarith, by ring, Or.inr ⟨s.le,
            Or.inr (Or.inl ⟨rfl, by ring, le_rfl⟩)⟩⟩
      · exact ⟨e + k, D - e, 2 * k, k0, by linarith, by linarith, le_rfl, by linarith,
          by ring, Or.inr ⟨s.le, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by linarith,
            le_rfl⟩))⟩⟩
    obtain ⟨al, be, de, I⟩ := point
    obtain ⟨x, mx, xh, -, -, xc, -⟩ := mk _ _ _ _ _ (Or.inl I)
    rw [← rj] at xc
    exact dom x k mx xh (by rw [xc]; ring) (rj ▸ hc) k1 k2
  · have low : z h < lv v h + e := by
      refine not_le.1 fun q => nt' ⟨fun _ => q, fun q' => ?_⟩
      rcases q' with q' | q'
      · exact absurd (q'.symm.trans rj) bd
      · exact absurd (q'.symm.trans rj) cd
    obtain ⟨k, k0, kc, k1, k2⟩ := pick e (by linarith)
    have I : InUp D e e' r k (e - k) (D - e + 2 * k) (2 * k) 0 := by
      refine ⟨k0, by linarith, by linarith, by linarith, le_rfl, by ring, ?_⟩
      rcases le_or_gt (e + e' - D) k with s | s
      · refine Or.inl ⟨s, kc.le, by linarith, ?_, (max_eq_left (by linarith)).symm⟩
        rw [max_eq_right (by linarith)]; ring
      · exact Or.inr ⟨s.le, Or.inl ⟨rfl, by ring, by linarith⟩⟩
    obtain ⟨x, mx, xh, -, -, -, xd⟩ := mk _ _ _ _ _ (Or.inl I)
    rw [← rj] at xd
    exact dom x k mx xh (by rw [xd]; ring) (rj ▸ hd) k1 k2

set_option maxHeartbeats 4000000 in
theorem b2G (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (zK : z ∉ Upp4 v h a b c d ∪ PG.Low v h a b c d)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (lz : Lev v h (z h))
    (uns0 : z h - lv v h < Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ∨
      z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c} ∨
      z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d}) :
    ∃ x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := factsG H T
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have sg := T.sig
  obtain ⟨D, hD⟩ : ∃ w, w = Ex v h {h, a, b} := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ w, w = Ex v h {h, a, c} := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ w, w = Ex v h {h, b, d} := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ w, w = Ex v h {h, c, d} := ⟨_, rfl⟩
  rw [← hD, ← he] at e1
  rw [← he, ← he'] at e2
  rw [← he'] at e0
  rw [← hD, ← he, ← he'] at sg
  have mk : ∀ k al be ga de : ℝ, InUp4 D e e' r k al be ga de →
      ∃ x ∈ Upp4 v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
        x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
        x d = v {h, d} - (lv v h + k) + de := by
    intro k al be ga de I
    rw [hD, he, he', hr] at I
    exact mk4 H T k al be ga de I
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  have L := lv_le h _ lz
  obtain ⟨k0, hk0⟩ : ∃ w, w = z h - lv v h := ⟨_, rfl⟩
  have k00 : 0 ≤ k0 := by linarith
  obtain ⟨sa, hsa⟩ : ∃ w, w = z h + z a - v {h, a} := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ w, w = z h + z b - v {h, b} := ⟨_, rfl⟩
  obtain ⟨sc, hsc⟩ : ∃ w, w = z h + z c - v {h, c} := ⟨_, rfl⟩
  obtain ⟨sd, hsd⟩ : ∃ w, w = z h + z d - v {h, d} := ⟨_, rfl⟩
  have sa0 : 0 ≤ sa := by rw [hsa]; linarith [P2 h a ha]
  have sb0 : 0 ≤ sb := by rw [hsb]; linarith [P2 h b hb]
  have sc0 : 0 ≤ sc := by rw [hsc]; linarith [P2 h c hc]
  have sd0 : 0 ≤ sd := by rw [hsd]; linarith [P2 h d hd]
  have total : sa + sb + sc + sd = D + 3 * k0 := by
    have f3 := F.f3
    have dD := F.dD
    rw [← hD] at dD
    linarith
  -- `z` itself is a point of an upper piece
  have onz : InUp4 D e e' r k0 sa sb sc sd → False := by
    intro I
    apply zK
    rw [hD, he, he', hr] at I
    exact Or.inl ⟨hz, k0, sa, sb, sc, sd, I, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  -- a point of the upper pieces with excesses above `sig`
  have finish : ∀ eta al be ga de : ℝ, 0 < eta → InUp4 D e e' r (k0 + eta) al be ga de →
      (sa + eta < al ∧ sb + eta < be ∧ al + be ≤ D + (k0 + eta)) ∨
      (sa + eta < al ∧ sc + eta < ga ∧ al + ga ≤ e + (k0 + eta)) ∨
      (sb + eta < be ∧ sd + eta < de ∧ be + de ≤ e' + (k0 + eta)) ∨
      (sc + eta < ga ∧ sd + eta < de ∧ ga + de ≤ (k0 + eta) + r) →
      ∃ x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d, VNM.Dominates v x z := by
    intro eta al be ga de eta0 I way
    obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk _ _ _ _ _ I
    have gh : z h < x h := by rw [xh]; linarith
    have x_ab : v {h, a, b} = v {h, a} + v {h, b} - lv v h + D := by
      have := F.Eab; rw [← hD] at this; linarith
    have x_ac : v {h, a, c} = v {h, a} + v {h, c} - lv v h + e := by
      have := F.Eac; rw [← he] at this; linarith
    have x_bd : v {h, b, d} = v {h, b} + v {h, d} - lv v h + e' := by
      have := F.Ebd; rw [← he'] at this; linarith
    have x_cd : v {h, c, d} = v {h, c} + v {h, d} - lv v h + r := by
      have : Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h := by
        unfold Ex; rw [X_triple h c d (by simp [hc, hd, cd])]
      rw [← hr] at this; linarith
    have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
    have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
    have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
    have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
    refine ⟨x, Or.inl mx, ?_⟩
    rcases way with ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩
    · exact dom_triple nab (by rw [xh, xa, xb]; linarith) gh (by rw [xa]; linarith)
        (by rw [xb]; linarith)
    · exact dom_triple nac (by rw [xh, xa, xc]; linarith) gh (by rw [xa]; linarith)
        (by rw [xc]; linarith)
    · exact dom_triple nbd (by rw [xh, xb, xd]; linarith) gh (by rw [xb]; linarith)
        (by rw [xd]; linarith)
    · exact dom_triple ncd (by rw [xh, xc, xd]; linarith) gh (by rw [xc]; linarith)
        (by rw [xd]; linarith)
  -- a small `eta` under three positive gaps
  have room : ∀ g1 g2 g3 : ℝ, 0 < g1 → 0 < g2 → 0 < g3 →
      ∃ eta, 0 < eta ∧ 4 * eta < g1 ∧ 4 * eta < g2 ∧ 4 * eta < g3 := by
    intro g1 g2 g3 p1 p2 p3
    obtain ⟨eta, x1, x2⟩ := exists_between (show (0:ℝ) < min (g1 / 4) (min (g2 / 4) (g3 / 4)) from
      lt_min (by linarith) (lt_min (by linarith) (by linarith)))
    have y1 := x2.trans_le (min_le_left _ _)
    have y2 := x2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have y3 := x2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨eta, x1, by linarith, by linarith, by linarith⟩
  rcases le_or_gt (e + e' - D) k0 with big | small
  · -- `k0 >= sigma`: the points of `U`
    have upU : ∀ k al be ga de : ℝ, e + e' - D ≤ k → k ≤ e → 0 ≤ al → 0 ≤ be →
        al + be ≤ D + k → ga = max 0 (be - (D - e)) → de = max 0 (al - (D - e')) →
        al + be + ga + de = D + 3 * k → InUp4 D e e' r k al be ga de :=
      fun k al be ga de s ke al0 be0 top eg ed t =>
        Or.inl ⟨by linarith, al0, be0, eg ▸ le_max_left _ _, ed ▸ le_max_left _ _, t,
          Or.inl ⟨s, ke, top, eg, ed⟩⟩
    by_cases u1 : k0 + sa < e
    · obtain ⟨be0, hbe0⟩ : ∃ w, w = (D + 3 * k0 + (D - e) - sa) / 2 := ⟨_, rfl⟩
      have b0 : 0 ≤ be0 - (D - e) := by linarith
      by_cases on : sd = 0 ∧ be0 = sb
      · exfalso
        obtain ⟨s0, s1⟩ := on
        refine onz (upU _ _ _ _ _ big (by linarith) sa0 sb0 (by linarith) ?_ ?_ total)
        · rw [max_eq_right (by linarith)]; linarith
        · rw [max_eq_left (by linarith)]; exact s0
      have point : ∀ eta : ℝ, 0 < eta → 4 * eta < e - k0 - sa →
          (sb + eta < (D + 3 * (k0 + eta) + (D - e) - (sa + 2 * eta)) / 2 ∨
            sc + eta < (D + 3 * (k0 + eta) + (D - e) - (sa + 2 * eta)) / 2 - (D - e)) →
          ∃ x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d, VNM.Dominates v x z := by
        intro eta eta0 sm way
        obtain ⟨al, hal⟩ : ∃ w, w = sa + 2 * eta := ⟨_, rfl⟩
        obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e) - al) / 2 := ⟨_, rfl⟩
        rw [← hal, ← hbe] at way
        have I := upU (k0 + eta) al be (be - (D - e)) 0 (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (max_eq_right (by linarith)).symm
          (max_eq_left (by linarith)).symm (by linarith)
        refine finish eta _ _ _ _ eta0 I ?_
        rcases way with w | w
        · exact Or.inl ⟨by linarith, w, by linarith⟩
        · exact Or.inr (Or.inl ⟨by linarith, w, by linarith⟩)
      have pos : sb < be0 ∨ sc < be0 - (D - e) := by
        by_contra q
        rw [not_or, not_lt, not_lt] at q
        exact on ⟨by linarith, by linarith⟩
      rcases pos with p | p
      · obtain ⟨eta, x1, x2, x3, -⟩ := room (e - k0 - sa) (be0 - sb) 1 (by linarith)
          (by linarith) one_pos
        exact point eta x1 x2 (Or.inl (by linarith))
      · obtain ⟨eta, x1, x2, x3, -⟩ := room (e - k0 - sa) (be0 - (D - e) - sc) 1 (by linarith)
          (by linarith) one_pos
        exact point eta x1 x2 (Or.inr (by linarith))
    by_cases u2 : k0 + sb < e'
    · obtain ⟨al0, hal0⟩ : ∃ w, w = (D + 3 * k0 + (D - e') - sb) / 2 := ⟨_, rfl⟩
      have a0 : 0 ≤ al0 - (D - e') := by linarith
      by_cases on : sc = 0 ∧ al0 = sa
      · exfalso
        obtain ⟨s0, s1⟩ := on
        refine onz (upU _ _ _ _ _ big (by linarith) sa0 sb0 (by linarith) ?_ ?_ total)
        · rw [max_eq_left (by linarith)]; exact s0
        · rw [max_eq_right (by linarith)]; linarith
      have point : ∀ eta : ℝ, 0 < eta → 4 * eta < e' - k0 - sb →
          (sa + eta < (D + 3 * (k0 + eta) + (D - e') - (sb + 2 * eta)) / 2 ∨
            sd + eta < (D + 3 * (k0 + eta) + (D - e') - (sb + 2 * eta)) / 2 - (D - e')) →
          ∃ x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d, VNM.Dominates v x z := by
        intro eta eta0 sm way
        obtain ⟨be, hbe⟩ : ∃ w, w = sb + 2 * eta := ⟨_, rfl⟩
        obtain ⟨al, hal⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e') - be) / 2 := ⟨_, rfl⟩
        rw [← hbe, ← hal] at way
        have I := upU (k0 + eta) al be 0 (al - (D - e')) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (max_eq_left (by linarith)).symm
          (max_eq_right (by linarith)).symm (by linarith)
        refine finish eta _ _ _ _ eta0 I ?_
        rcases way with w | w
        · exact Or.inl ⟨w, by linarith, by linarith⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, w, by linarith⟩))
      have pos : sa < al0 ∨ sd < al0 - (D - e') := by
        by_contra q
        rw [not_or, not_lt, not_lt] at q
        exact on ⟨by linarith, by linarith⟩
      rcases pos with p | p
      · obtain ⟨eta, x1, x2, x3, -⟩ := room (e' - k0 - sb) (al0 - sa) 1 (by linarith)
          (by linarith) one_pos
        exact point eta x1 x2 (Or.inl (by linarith))
      · obtain ⟨eta, x1, x2, x3, -⟩ := room (e' - k0 - sb) (al0 - (D - e') - sd) 1 (by linarith)
          (by linarith) one_pos
        exact point eta x1 x2 (Or.inr (by linarith))
    exfalso
    rcases uns0 with q | q | q
    · linarith
    · exact u1 (by rw [hk0, hsa, he]; exact q)
    · exact u2 (by rw [hk0, hsb, he']; exact q)
  -- `k0 < sigma`: the faces
  have low : ∀ k al be ga de : ℝ, 0 ≤ k → k ≤ e + e' - D → 0 ≤ al → 0 ≤ be → 0 ≤ ga →
      0 ≤ de → al + be + ga + de = D + 3 * k →
      ((de = 0 ∧ ga = be - (D - e) ∧ al + be ≤ D + k) ∨
        (ga = 0 ∧ de = al - (D - e') ∧ e + k ≤ al) ∨
        (al + ga = e + k ∧ be + de = D - e + 2 * k ∧ D + k ≤ al + be ∧ k + r ≤ ga + de) ∨
        (al = e + k ∧ ga = 0 ∧ be + de = D - e + 2 * k ∧ D - e - (e + e' - D) + k ≤ be ∧
          be ≤ D - e)) → InUp4 D e e' r k al be ga de :=
    fun k al be ga de k0' ks al0 be0 ga0 de0 t way =>
      Or.inl ⟨k0', al0, be0, ga0, de0, t, Or.inr ⟨ks, way⟩⟩
  by_cases u1 : k0 + sa < e
  · -- `G1`
    obtain ⟨be0, hbe0⟩ : ∃ w, w = (D + 3 * k0 + (D - e) - sa) / 2 := ⟨_, rfl⟩
    have b0 : 0 ≤ be0 - (D - e) := by linarith
    by_cases on : sd = 0 ∧ be0 = sb
    · exfalso
      obtain ⟨s0, s1⟩ := on
      exact onz (low _ _ _ _ _ k00 small.le sa0 sb0 sc0 sd0 total
        (Or.inl ⟨s0, by linarith, by linarith⟩))
    have point : ∀ eta : ℝ, 0 < eta → 4 * eta < e - k0 - sa → 4 * eta < e + e' - D - k0 →
        (sb + eta < (D + 3 * (k0 + eta) + (D - e) - (sa + 2 * eta)) / 2 ∨
          sc + eta < (D + 3 * (k0 + eta) + (D - e) - (sa + 2 * eta)) / 2 - (D - e)) →
        ∃ x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d, VNM.Dominates v x z := by
      intro eta eta0 sm sm2 way
      obtain ⟨al, hal⟩ : ∃ w, w = sa + 2 * eta := ⟨_, rfl⟩
      obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e) - al) / 2 := ⟨_, rfl⟩
      rw [← hal, ← hbe] at way
      have I := low (k0 + eta) al be (be - (D - e)) 0 (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (Or.inl ⟨rfl, rfl, by linarith⟩)
      refine finish eta _ _ _ _ eta0 I ?_
      rcases way with w | w
      · exact Or.inl ⟨by linarith, w, by linarith⟩
      · exact Or.inr (Or.inl ⟨by linarith, w, by linarith⟩)
    have pos : sb < be0 ∨ sc < be0 - (D - e) := by
      by_contra q
      rw [not_or, not_lt, not_lt] at q
      exact on ⟨by linarith, by linarith⟩
    rcases pos with p | p
    · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e - k0 - sa) (e + e' - D - k0) (be0 - sb)
        (by linarith) (by linarith) (by linarith)
      exact point eta x1 x2 x3 (Or.inl (by linarith))
    · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e - k0 - sa) (e + e' - D - k0) (be0 - (D - e) - sc)
        (by linarith) (by linarith) (by linarith)
      exact point eta x1 x2 x3 (Or.inr (by linarith))
  have u1 := not_lt.1 u1
  -- `G2`, when `sig_b < B - sigma + k0`
  have g2 : sb < D - e - (e + e' - D) + k0 →
      ∃ x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d, VNM.Dominates v x z := by
    intro sbl
    obtain ⟨al0, hal0⟩ : ∃ w, w = (D + 3 * k0 + (D - e') - sb) / 2 := ⟨_, rfl⟩
    have big : e + k0 ≤ al0 := by linarith
    by_cases on : al0 = sa ∧ al0 - (D - e') = sd
    · exfalso
      obtain ⟨s0, s1⟩ := on
      exact onz (low _ _ _ _ _ k00 small.le sa0 sb0 sc0 sd0 total
        (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    have point : ∀ eta : ℝ, 0 < eta → 4 * eta < e + e' - D - k0 →
        4 * eta < D - e - (e + e' - D) + k0 - sb →
        (sa + eta < al0 + eta / 2 ∨ sd + eta < al0 + eta / 2 - (D - e')) →
        ∃ x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d, VNM.Dominates v x z := by
      intro eta eta0 sm sm2 way
      have I := low (k0 + eta) (al0 + eta / 2) (sb + 2 * eta) 0 (al0 + eta / 2 - (D - e'))
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩))
      refine finish eta _ _ _ _ eta0 I ?_
      rcases way with w | w
      · exact Or.inl ⟨w, by linarith, by linarith⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, w, by linarith⟩))
    have pos : sa < al0 ∨ sd < al0 - (D - e') := by
      by_contra q
      rw [not_or, not_lt, not_lt] at q
      exact on ⟨by linarith, by linarith⟩
    rcases pos with p | p
    · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0)
        (D - e - (e + e' - D) + k0 - sb) (al0 - sa) (by linarith) (by linarith) (by linarith)
      exact point eta x1 x2 x3 (Or.inl (by linarith))
    · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0)
        (D - e - (e + e' - D) + k0 - sb) (al0 - (D - e') - sd) (by linarith) (by linarith)
        (by linarith)
      exact point eta x1 x2 x3 (Or.inr (by linarith))
  -- a point of `F`, the face of `G3` with `ga + de = 2 k`
  have Fpt : ∀ k q : ℝ, 0 ≤ k → k ≤ e + e' - D → 0 ≤ q → q ≤ 2 * k →
      InUp4 D e e' r k (e + k - q) (D - e + q) q (2 * k - q) := fun k q k0' ks q0 qk =>
    Or.inr ⟨k0', ks, q0, qk, by linarith, rfl, rfl, rfl⟩
  rcases lt_trichotomy (e + k0 - sa - sc) 0 with DS | DS | DS
  · -- `D_S < 0`
    rcases le_or_gt (D - e) sb with b1 | b1
    · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (D - e + 2 * k0 - sb - sd) 1
        (by linarith) (by linarith) one_pos
      have I := Fpt (k0 + eta) (sb + 2 * eta - (D - e)) (by linarith) (by linarith)
        (by linarith) (by linarith)
      refine finish eta _ _ _ _ x1 I (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))
    rcases lt_or_ge sd (e + e' - D + k0) with d1 | d1
    swap
    · exact g2 (by linarith)
    obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (D - e + 2 * k0 - sb - sd)
      (min (e + e' - D + k0 - sd) (D - e - sb)) (by linarith) (by linarith)
      (lt_min (by linarith) (by linarith))
    have y1 := x4.trans_le (min_le_left _ _)
    have y2 := x4.trans_le (min_le_right _ _)
    obtain ⟨be, hbe⟩ : ∃ w, w = max (sb + 2 * eta) (D - e - (e + e' - D) + (k0 + eta)) :=
      ⟨_, rfl⟩
    have l1 : sb + 2 * eta ≤ be := hbe ▸ le_max_left _ _
    have l2 : D - e - (e + e' - D) + (k0 + eta) ≤ be := hbe ▸ le_max_right _ _
    have l3 : be ≤ D - e := by rw [hbe]; exact max_le (by linarith) (by linarith)
    have l4 : sd + eta < D - e + 2 * (k0 + eta) - be := by
      have : be < D - e + 2 * (k0 + eta) - sd - eta := by
        rw [hbe]; exact max_lt (by linarith) (by linarith)
      linarith
    have I := low (k0 + eta) (e + (k0 + eta)) be 0 (D - e + 2 * (k0 + eta) - be)
      (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by ring)
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, l2, l3⟩)))
    exact finish eta _ _ _ _ x1 I (Or.inr (Or.inr (Or.inl
      ⟨by linarith, l4, by linarith⟩)))
  · -- `D_S = 0`
    rcases lt_or_ge sb (D - e - (e + e' - D) + k0) with b1 | b1
    · exact g2 b1
    rcases lt_trichotomy (D + k0 - sa - sb) 0 with DT | DT | DT
    · rcases le_or_gt (k0 + r) (sc + sd) with c1 | c1
      · exact (onz (low _ _ _ _ _ k00 small.le sa0 sb0 sc0 sd0 total
          (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, c1⟩))))).elim
      rcases lt_or_ge k0 r with kr | kr
      · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (2 * k0 - sc - sd) (r - k0)
          (by linarith) (by linarith) (by linarith)
        have I := Fpt (k0 + eta) (sc + 2 * eta) (by linarith) (by linarith) (by linarith)
          (by linarith)
        exact finish eta _ _ _ _ x1 I (Or.inr (Or.inr (Or.inr
          ⟨by linarith, by linarith, by linarith⟩)))
      obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (k0 + r - sc - sd) (e - k0)
        (by linarith) (by linarith) (by linarith)
      have I := low (k0 + eta) (e + (k0 + eta) - (sc + 2 * eta))
        (D - e + 2 * (k0 + eta) - (k0 + eta + r - (sc + 2 * eta))) (sc + 2 * eta)
        (k0 + eta + r - (sc + 2 * eta)) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by ring)
        (Or.inr (Or.inr (Or.inl ⟨by ring, by ring, by linarith, by linarith⟩)))
      exact finish eta _ _ _ _ x1 I (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩)))
    · have I := Fpt k0 sc k00 small.le sc0 (by linarith)
      have e4 : e + k0 - sc = sa := by linarith
      have e5 : D - e + sc = sb := by linarith
      have e6 : 2 * k0 - sc = sd := by linarith
      rw [e4, e5, e6] at I
      exact (onz I).elim
    rcases eq_or_lt_of_le sc0 with c1 | c1
    · exact (onz (low _ _ _ _ _ k00 small.le sa0 sb0 sc0 sd0 total
        (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, b1,
          by linarith⟩))))).elim
    obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (D + k0 - sa - sb) sc
      (by linarith) DT c1
    have I := Fpt (k0 + eta) (sc - eta) (by linarith) (by linarith) (by linarith) (by linarith)
    exact finish eta _ _ _ _ x1 I (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  · -- `D_S > 0`
    obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (e + k0 - sa - sc) 1
      (by linarith) DS one_pos
    have I := Fpt (k0 + eta) (e + (k0 + eta) - (sa + 2 * eta)) (by linarith) (by linarith)
      (by linarith) (by linarith)
    exact finish eta _ _ _ _ x1 I (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))

section
variable {h a b c d : Fin 5}

theorem zdata4 (H : Game v) (T : FourG v h a b c d)
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c})
    (κ : ℝ) (kk : Ex v h {h, a, c} + Ex v h {h, b, d} ≤ Ex v h {h, a, b} + κ) :
    ZData4 v h a b c d κ := by
  have n := T.nodup
  have N := zn H n
  have Nt := tnums H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have D := Nt.D
  have good : ∀ s t : Fin 5, [h, s, t].Nodup → ({h, s, t} : Finset (Fin 5)) ≠ {h, a, b} →
      ({h, s, t} : Finset (Fin 5)) ≠ {h, a, c} → ({h, s, t} : Finset (Fin 5)) ≠ {h, b, d} →
      ({h, s, t} : Finset (Fin 5)) ≠ {h, c, d} → Ex v h {h, s, t} ≤ 0 :=
    fun s t m n1 n2 n3 n4 => by
      by_contra q
      rcases T.only _ (tri_mem h s t m) (not_le.1 q) with r | r | r | r
      exacts [n1 r, n2 r, n3 r, n4 r]
  have gad : Ex v h {h, a, d} ≤ 0 := good a d (by simp [ha, hd, ad])
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]))
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm cd]))
    (tri_ne_of_mem (x := a) (by simp) (by simp [Ne.symm ha, ab, ad]))
    (tri_ne_of_mem (x := a) (by simp) (by simp [Ne.symm ha, ac, ad]))
  have gbc : Ex v h {h, b, c} ≤ 0 := good b c (by simp [hb, hc, bc])
    (tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]))
    (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]))
    (tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm bc, cd]))
    (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]))
  have S : ∀ s p q r : Fin 5, [h, s, p, q, r].Nodup → Pn v h s ≤ v {h, s} →
      v {h, s, p} + v {h, s, q} + v {h, s, r} - 1 ≤ 2 * v {h, s} := by
    intro s p q r m h5
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨-, -, ⟨pq, pr⟩, qr⟩ := m0
    unfold Pn at h5
    rw [univ_pair m, sum3 (fun j => v {h, s, j}) p q r (by simp [pq, pr, qr])] at h5
    linarith
  have Sa := S a b c d n h5a
  have Sb := S b a c d (by
    simp [ha, hb, hc, hd, Ne.symm ab, cd, ac, ad, bc, bd]) h5b
  have Sc := S c a b d (by
    simp [ha, hb, hc, hd, Ne.symm ac, Ne.symm bc, cd, ab, ad, bd]) h5c
  have e1 : v {h, c, a} = v {h, a, c} := by rw [Finset.pair_comm]
  have e2 : v {h, c, b} = v {h, b, c} := by rw [Finset.pair_comm]
  have e3 : v {h, b, a} = v {h, a, b} := by rw [Finset.pair_comm]
  have f := N.f
  have Eab := N.Eab
  have Eac := N.Eac
  have Ead := N.Ead
  have Ebc := N.Ebc
  have Ebd := N.Ebd
  have Ecd := N.Ecd
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have bac := T.bac
  have bbd := T.bbd
  have sig := T.sig
  refine ⟨n, D, T.bcd, lecd, le1, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 4000000 in
/-- (L), (B1), (B2), (B3) for the four-cycle with `sigma > 0`: the upper pieces with `F`, the lower pieces and `Z`. -/
theorem props_fourG (H : Game v) (T : FourG v h a b c d) (h1 : Arm v h (lv v h))
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c}) :
    Props v h (Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := zdata4 H T h5a h5b h5c
    (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) (by linarith)
  have D := Z.D
  have H' := cut_game H T
  have T' := cut_bad H T
  have lv' := cut_lv H T
  have imp' := cut_imp (v := v) T
  have lev' : ∀ t, Lev v h t → Lev (cut v h c d) h t := fun t l =>
    (lev_lv (v := cut v h c d) h).mono (lv'.symm ▸ lv_le h _ l)
  have back : ∀ z : Fin 5 → ℝ, (∃ x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d,
        VNM.Dominates v x z) →
      ∃ x ∈ (Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d) ∪ VNM.core v,
        VNM.Dominates v x z := fun z ⟨x, xm, q⟩ => ⟨x, Or.inl (Or.inl xm), q⟩
  have zfin : ∀ (z x : Fin 5 → ℝ), x ∈ ZK v h a b c d → VNM.Dominates v x z →
      ∃ x ∈ (Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d) ∪ VNM.core v,
        VNM.Dominates v x z := fun z x xm q => ⟨x, Or.inl (Or.inr xm), q⟩
  refine ⟨fun z hz zK _ nl => ?_, ?_, ?_, ?_⟩
  · -- (L)
    obtain ⟨x, xm, q⟩ := PG.lowerG H' T' z (imp'.symm ▸ hz)
      (fun q => zK (Or.inl (Or.inr (cut_Low H T ▸ q)))) (fun l => nl ((lev_lv h).mono (lv' ▸ lv_le h _ l)))
    rw [cut_Low H T] at xm
    exact back z ⟨x, Or.inr xm, cut_dom T q⟩
  · -- (B1)
    intro j jh z hz zK _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have m' : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    have pj : cut v h c d {h, j} = v {h, j} := cut_pair n (Ne.symm jh)
    by_cases tri : (j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) ∧
        (j = b ∨ j = c → lv v h + Ex v h {h, b, d} ≤ z h)
    swap
    · exact back z (b1G H T j jh z hz zj lz tri)
    obtain ⟨ca, cb⟩ := tri
    have thr : lv v h + Ex v h {h, c, d} ≤ z h →
        lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) ≤ z h →
        Thr v h j (z h) := by
      intro big big2
      refine ⟨lz, h1.mono L, fun U U' cU mU cU' mU' cp => ?_⟩
      have mem : ∀ V : Finset (Fin 5), V.card = 3 → h ∈ V → V ∈ tri h := fun V x y => by
        simp only [_root_.VNM.Tops.tri, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
      by_cases bU : 0 < Ex v h U
      swap
      · exact Or.inl (lev_of_good (not_lt.1 bU))
      by_cases bU' : 0 < Ex v h U'
      swap
      · exact Or.inr (Or.inl (lev_of_good (not_lt.1 bU')))
      refine Or.inr (Or.inr ?_)
      have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
      rw [S]
      have fin : Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) →
          X v h U + X v h U' + 3 * fv v h ≤ z h := fun q => by
        unfold Ex at q D
        linarith
      apply fin
      have le1 := T.le1
      have le2 := T.le2
      have lecd := T.lecd
      have bcd := T.bcd
      have sg := T.sig
      have k0 : 0 ≤ z h - lv v h := by linarith
      have symm : ∀ x y : Finset (Fin 5), Couple h j x y → Couple h j y x := by
        rintro x y ⟨ne, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · exact ⟨ne.symm, Or.inl c'.symm⟩
        · exact ⟨ne.symm, Or.inr (Or.inl ⟨m2, m1⟩)⟩
        · exact ⟨ne.symm, Or.inr (Or.inr ⟨m2, m1⟩)⟩
      have C1 : Couple h j {h, a, b} {h, a, c} →
          Ex v h {h, a, b} + Ex v h {h, a, c} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
        rintro ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · have x1 : a ∈ ({h, a, b} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
          have x2 : a ∈ ({h, a, c} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
          exact absurd x2 (Finset.disjoint_left.1 c' x1)
        · have : j = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or] at m1 m2
            rcases m1 with r | r
            · exact r
            rcases m2 with r' | r'
            · exact r'
            exact absurd (r.symm.trans r') bc
          linarith [ca (Or.inl this)]
        · have : j = d := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or, not_or] at m1 m2
            rcases m' with r | r | r | r
            · exact absurd r m1.1
            · exact absurd r m1.2
            · exact absurd r m2.2
            · exact r
          linarith [ca (Or.inr this)]
      have C2 : Couple h j {h, a, b} {h, b, d} →
          Ex v h {h, a, b} + Ex v h {h, b, d} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
        rintro ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · have x1 : b ∈ ({h, a, b} : Finset (Fin 5)).erase h := by simp [Ne.symm hb]
          have x2 : b ∈ ({h, b, d} : Finset (Fin 5)).erase h := by simp [Ne.symm hb]
          exact absurd x2 (Finset.disjoint_left.1 c' x1)
        · have : j = b := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or] at m1 m2
            rcases m1 with r | r
            · rcases m2 with r' | r'
              · exact r'
              exact absurd (r.symm.trans r') ad
            · exact r
          linarith [cb (Or.inl this)]
        · have : j = c := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or, not_or] at m1 m2
            rcases m' with r | r | r | r
            · exact absurd r m1.1
            · exact absurd r m1.2
            · exact r
            · exact absurd r m2.2
          linarith [cb (Or.inr this)]
      have C3 : Ex v h {h, a, c} + Ex v h {h, b, d} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
        linarith
      rcases T.only U (mem U cU mU) bU with r | r | r | r <;>
        rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r' | r' <;>
        rw [r, r'] at cp ⊢
      all_goals first
        | exact absurd rfl cp.1
        | exact C1 cp
        | exact C2 cp
        | exact C3
        | (rw [add_comm]; exact C1 (symm _ _ cp))
        | (rw [add_comm]; exact C2 (symm _ _ cp))
        | (rw [add_comm]; exact C3)
        | linarith
    have sk : lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) ≤ z h := by
      have le1 := T.le1
      have le2 := T.le2
      rcases m' with r | r | r | r
      · linarith [ca (Or.inl r)]
      · linarith [cb (Or.inl r)]
      · linarith [cb (Or.inr r)]
      · linarith [ca (Or.inr r)]
    have zr : z h < lv v h + Ex v h {h, c, d} := not_le.1 fun q => nt (thr q sk)
    have bcd := T.bcd
    have zj0 := z0 j
    have fin : ∀ (y : ℝ) (x : Fin 5 → ℝ), x ∈ ZK v h a b c d → x h = y → x j = v {h, j} - y →
        z h < y → y < v {h, j} - z j →
        ∃ x ∈ (Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d) ∪ VNM.core v,
          VNM.Dominates v x z := by
      intro y x xm xh xj y1 y4
      refine zfin z x xm (dom_pair (p := h) (q := j) (Ne.symm jh) ?_ ?_ ?_)
      all_goals linarith
    obtain ⟨y, y1, y2⟩ := exists_between
      (lt_min zr (show z h < v {h, j} - z j by linarith))
    have y3 := y2.trans_le (min_le_left _ _)
    have y4 := y2.trans_le (min_le_right _ _)
    have sa := Z.sa
    have sb := Z.sb
    have sc := Z.sc
    have sd := Z.sd
    have X1 := Z.X1
    have bac := T.bac
    have bbd := T.bbd
    have le1 := T.le1
    have le2 := T.le2
    have sg := T.sig
    have Ead : Ex v h {h, a, d} ≤ 0 := by linarith
    have Ebc : Ex v h {h, b, c} ≤ 0 := by linarith
    rcases m' with r | r | r | r
    · have big := ca (Or.inl r)
      obtain ⟨x, xm, e1, e2, -⟩ := mem_Z4 H Z (y - lv v h) 0 (y - lv v h + Ex v h {h, a, c})
        (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
    · have big := cb (Or.inl r)
      obtain ⟨x, xm, e1, -, e3, -⟩ := mem_Z4 H Z (y - lv v h) (Ex v h {h, a, b} + (y - lv v h))
        (y - lv v h - Ex v h {h, b, d}) (by linarith) (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
    · have big := cb (Or.inr r)
      obtain ⟨x, xm, e1, -, -, e4, -⟩ := mem_Z4 H Z (y - lv v h)
        (Ex v h {h, a, c} + (y - lv v h)) 0
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
    · have big := ca (Or.inr r)
      obtain ⟨mx, hmx⟩ : ∃ w, w = max 0 (y - lv v h + Ex v h {h, a, d}) := ⟨_, rfl⟩
      have mx0 : 0 ≤ mx := hmx ▸ le_max_left _ _
      have mx1 : y - lv v h + Ex v h {h, a, d} ≤ mx := hmx ▸ le_max_right _ _
      have mx2 : mx ≤ Ex v h {h, a, b} - Ex v h {h, b, d} := by
        rw [hmx]; exact max_le (by linarith) (by linarith)
      have mx3 : mx ≤ y - lv v h := by rw [hmx]; exact max_le (by linarith) (by linarith)
      obtain ⟨x, xm, e1, -, -, -, e5⟩ := mem_Z4 H Z (y - lv v h) mx (2 * (y - lv v h))
        (by linarith) (by linarith) mx0 (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have L := lv_le h _ (lz h)
    have P2' : ∀ p q : Fin 5, p ≠ q → cut v h c d {p, q} ≤ z p + z q := fun p q pq => by
      rw [cut_pair n pq]; exact P2 p q pq
    by_cases uns : z h - lv v h < Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ∨
        z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c} ∨
        z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d}
    · exact back z (b2G H T z hz (fun q => zK (Or.inl q)) P2 (lz h) uns)
    rw [not_or, not_or, not_lt, not_lt, not_lt] at uns
    obtain ⟨Us, Ua, Ub⟩ := uns
    have s0 : ∀ j, h ≠ j → 0 ≤ z h + z j - v {h, j} := fun j hj => by
      have := P2 h j hj; linarith
    have sa0 := s0 a ha
    have sb0 := s0 b hb
    have Ead : Ex v h {h, a, d} ≤ 0 := by
      have := Z.sa; have := T.bac; linarith
    have Ebc : Ex v h {h, b, c} ≤ 0 := by
      have := Z.sb; have := T.bbd; linarith
    by_cases zr : z h < lv v h + Ex v h {h, c, d}
    · obtain ⟨x, xm, xd⟩ := Z_upper4 H Z z hz (fun q => zK (Or.inr q)) L zr (P2 h a ha)
        (P2 h b hb) (P2 h c hc) (P2 h d hd) (by linarith) (by linarith) (by linarith)
        (by linarith) Us
      exact zfin z x xm xd
    exfalso
    apply ns
    have big := not_lt.1 zr
    have D3 : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := D
    -- the couples of bad triples
    have two : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' →
        Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) ∨
        ∃ p, p ≠ h ∧ p ∈ U ∧ p ∈ U' ∧
          Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) + (z h + z p - v {h, p}) := by
      intro U m U' m' ne
      have le1 := T.le1
      have le2 := T.le2
      have lecd := T.lecd
      have bab := T.bab
      have sg := T.sig
      have max : ∀ V ∈ tri h, Ex v h V ≤ Ex v h {h, a, b} := fun V mV => by
        by_cases q : 0 < Ex v h V
        · rcases T.only V mV q with r | r | r | r <;> rw [r]
          · exact le1
          · exact le2.trans le1
          · exact lecd
        · linarith [not_lt.1 q]
      have a1 := max U m
      have a2 := max U' m'
      by_cases bU : 0 < Ex v h U
      swap
      · exact Or.inl (by linarith [not_lt.1 bU])
      by_cases bU' : 0 < Ex v h U'
      swap
      · exact Or.inl (by linarith [not_lt.1 bU'])
      have c1 : Ex v h {h, a, b} + Ex v h {h, a, c} ≤ Ex v h {h, a, b} + (z h - lv v h)
          + (z h + z a - v {h, a}) := by linarith
      have c2 : Ex v h {h, a, b} + Ex v h {h, b, d} ≤ Ex v h {h, a, b} + (z h - lv v h)
          + (z h + z b - v {h, b}) := by linarith
      rcases T.only U m bU with r | r | r | r <;> rcases T.only U' m' bU' with r' | r' | r' | r'
      all_goals first
        | exact absurd (r.trans r'.symm) ne
        | exact Or.inl (by rw [r, r']; linarith)
        | (refine Or.inr ⟨a, Ne.symm ha, ?_, ?_, ?_⟩
           · rw [r]; simp
           · rw [r']; simp
           · rw [r, r']; linarith)
        | (refine Or.inr ⟨b, Ne.symm hb, ?_, ?_, ?_⟩
           · rw [r]; simp
           · rw [r']; simp
           · rw [r, r']; linarith)
    have disj : ∀ j k x o : Fin 5, [h, j, k].Nodup → [h, x, o].Nodup → j ≠ x → j ≠ o →
        k ≠ x → k ≠ o → Ex v h {h, j, k} + Ex v h {h, x, o}
          ≤ 3 * (lv v h - fv v h) + (z h - lv v h) := by
      intro j k x o m1 m2 jx jo kx ko
      have m10 := m1
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at m10
      obtain ⟨⟨hj, hk⟩, jk⟩ := m10
      have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, x, o} :=
        tri_ne_of_mem (x := j) (by simp) (by simp [Ne.symm hj, jx, jo])
      rcases two _ (tri_mem h j k m1) _ (tri_mem h x o m2) ne with r | ⟨p, ph, p1, p2, -⟩
      · linarith
      simp only [Finset.mem_insert, Finset.mem_singleton, ph, false_or] at p1 p2
      rcases p1 with r1 | r1 <;> rcases p2 with r2 | r2
      · exact absurd (r1.symm.trans r2) jx
      · exact absurd (r1.symm.trans r2) jo
      · exact absurd (r1.symm.trans r2) kx
      · exact absurd (r1.symm.trans r2) ko
    refine safe_of_excess h1 z (lz h) S Sc hS (fun j k x o nn _ => ?_)
      (fun j k x o nn _ => ?_) (fun j k x o nn _ => ?_)
    all_goals
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at nn
      obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn
    · exact disj j k x o (by simp [hj, hk, jk]) (by simp [hx, ho, xo]) jx jo kx ko
    · have P := P2 h j hj
      have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, j, o} :=
        tri_ne_of_mem (x := k) (by simp) (by simp [Ne.symm hk, Ne.symm jk, ko])
      rcases two _ (tri_mem h j k (by simp [hj, hk, jk])) _ (tri_mem h j o (by simp [hj, ho, jo]))
        ne with r | ⟨p, ph, p1, p2, r⟩
      · linarith
      have pj : p = j := by
        simp only [Finset.mem_insert, Finset.mem_singleton, ph, false_or] at p1 p2
        rcases p1 with r1 | r1
        · exact r1
        rcases p2 with r2 | r2
        · exact r2
        exact absurd (r1.symm.trans r2) ko
      rw [pj] at r
      linarith
    · exact disj j x k o (by simp [hj, hx, jx]) (by simp [hk, ho, ko]) jk jo (Ne.symm kx) xo
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ q
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

end

/-! ### Witness -/

/-- In hundredths: pairs 30, triple `012` 55, `013` and `024` 54, `034` 53, the others 45,
four-sets 70. -/
def fn5 (S : Finset (Fin 5)) : ℕ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 30
  else if S.card = 3 then (if S = {0, 1, 2} then 55
    else if S = {0, 1, 3} ∨ S = {0, 2, 4} then 54 else if S = {0, 3, 4} then 53 else 45)
  else if S.card = 4 then 70 else 100

noncomputable def fv5 (S : Finset (Fin 5)) : ℝ := (fn5 S : ℝ) / 100

theorem fn5_bounds : ∀ S : Finset (Fin 5),
    (S.card = 1 → fn5 S = 0) ∧ (S.card = 2 → fn5 S = 30) ∧
    (S.card = 3 → 45 ≤ fn5 S ∧ fn5 S ≤ 55) ∧ (S.card = 4 → fn5 S = 70) := by decide

theorem fn5_h5 : ∀ p q : Fin 5, p ≠ q →
    ∑ j ∈ Finset.univ \ {p, q}, fn5 {p, q, j} ≤ 100 + 2 * fn5 {p, q} := by decide

theorem f5_val (S : Finset (Fin 5)) (k : ℕ) (h : fn5 S = k) : fv5 S = k / 100 := by
  unfold fv5; rw [h]

theorem f5_game : Game fv5 where
  univ := by rw [f5_val _ 100 (by decide)]; norm_num
  single i := by rw [f5_val _ 0 ((fn5_bounds _).1 rfl)]; norm_num
  two S h := by rw [f5_val _ 30 ((fn5_bounds S).2.1 h)]; norm_num
  three S h := by
    have q := (fn5_bounds S).2.2.1 h
    unfold fv5
    have a : (45:ℝ) ≤ fn5 S := by exact_mod_cast q.1
    have b : (fn5 S : ℝ) ≤ 55 := by exact_mod_cast q.2
    constructor <;> linarith
  four S h := by rw [f5_val _ 70 ((fn5_bounds S).2.2.2 h)]; norm_num
  empty := by rw [f5_val _ 0 (by decide)]; norm_num

/-- The hypotheses can hold: player `0` has a four-cycle with `sigma > 0`, and `props_fourG` applies to it. -/
theorem witnessFourG : Game fv5 ∧ H5 fv5 ∧ FourG fv5 0 1 2 3 4 ∧
    ∃ Kh : Set (Fin 5 → ℝ), Props fv5 0 Kh := by
  have h5 : H5 fv5 := by
    intro p q h
    have : ((∑ j ∈ Finset.univ \ {p, q}, fn5 {p, q, j} : ℕ) : ℝ) ≤ 100 + 2 * fn5 {p, q} := by
      exact_mod_cast fn5_h5 p q h
    rw [Nat.cast_sum] at this
    unfold Pn fv5
    rw [← Finset.sum_div]
    linarith
  have two : ∀ p q : Fin 5, p ≠ q → fv5 {p, q} = 30/100 := fun p q h =>
    f5_val _ 30 ((fn5_bounds _).2.1 (Finset.card_pair h))
  have rows : Lev fv5 0 (3/40) := by
    refine ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two 0 j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le := (f5_game.three _ c).2
      rw [two 0 x hx.symm, two 0 y hy.symm]; linarith
  have l : lv fv5 0 = 3/40 := by
    refine le_antisymm (lv_le 0 _ rows) ?_
    have := arm_le_lv (v := fv5) (h := 0) (j := 1) (k := 2) (x := 3) (y := 4) (by decide)
    rw [two 0 3 (by decide), two 0 4 (by decide), f5_val {0, 1, 2} 55 (by decide)] at this
    exact le_trans (by norm_num) this
  have exv : ∀ (x y : Fin 5) (k : ℕ), [(0:Fin 5), x, y].Nodup → fn5 {0, x, y} = k →
      Ex fv5 0 {0, x, y} = (k:ℝ)/100 - 21/40 := by
    intro x y k nd e
    have nd0 := nd
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at nd0
    unfold Ex
    rw [X_triple _ _ _ nd, f5_val _ k e, two 0 x nd0.1.1, two 0 y nd0.1.2, l]
    ring
  have e1 := exv 1 2 55 (by decide) (by decide)
  have e2 := exv 1 3 54 (by decide) (by decide)
  have e3 := exv 2 4 54 (by decide) (by decide)
  have e4 := exv 3 4 53 (by decide) (by decide)
  have bad : ∀ U : Finset (Fin 5), U.card = 3 → 0 ∈ U → fn5 U = 45 ∨
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} ∨ U = {0, 3, 4} := by decide
  have XU : ∀ U ∈ tri 0, Ex fv5 0 U = fv5 U - 60/100 + lv fv5 0 := by
    intro U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two 0 j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  have T : FourG fv5 0 1 2 3 4 := by
    refine ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e3]; norm_num,
      by rw [e4]; norm_num, by rw [e1, e2]; norm_num, le_of_eq (by rw [e2, e3]),
      by rw [e1, e2, e3]; norm_num, by rw [e4, e1]; norm_num, fun U hU q => ?_⟩
    have hU' := hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU'
    rcases bad U hU'.1.2 hU'.2 with b | b
    · rw [XU U hU, f5_val U 45 b, l] at q
      norm_num at q
    · exact b
  have arm : Arm fv5 0 (lv fv5 0) := by
    intro u hu
    have four : fv5 (Finset.univ.erase u) = 70/100 := by
      have : ∀ u : Fin 5, fn5 (Finset.univ.erase u) = 70 := by decide
      exact f5_val _ 70 (this u)
    rw [four, two 0 u hu.symm, l]
    norm_num
  exact ⟨f5_game, h5, T, _, props_fourG f5_game T arm (h5 0 1 (by decide)) (h5 0 2 (by decide))
    (h5 0 3 (by decide))⟩

end FG

end VNM.Tops

#print axioms VNM.Tops.FG.props_fourG
#print axioms VNM.Tops.FG.witnessFourG
