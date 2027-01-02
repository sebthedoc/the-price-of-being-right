import CutF
import CutPG
import FourG5

/-!
[J.4]-[J.6] for a four-cycle player with `sigma > 0` under the cuts.
-/

set_option maxHeartbeats 8000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace PG

theorem lowerGM (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) :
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

/-- The cut of the couple at `d` implies that of the couple at `a`, so only the pairs `ad` and
`bc` are cut, and `ad` only when the couple at `a` is joint. -/
theorem cutF4 (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d) {x : Fin 5 → ℝ}
    (ca : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 →
      v {a, d} ≤ x a + x d)
    (cb : v {b, c} ≤ x b + x c) : x ∈ Cut v h := by
  intro i j C
  obtain ⟨u, w, n, bu, bw, J⟩ := C
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hi, hu, hw, hj⟩, ⟨iu, iw, ij⟩, ⟨uw, uj⟩, wj⟩ := n0
  have nt := T.nodup
  have nt0 := nt
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at nt0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := nt0
  have bad : ∀ x y : Fin 5, [h, x, y].Nodup → 0 < Ex v h {h, x, y} →
      (x = a ∧ (y = b ∨ y = c)) ∨ (x = b ∧ (y = a ∨ y = d)) ∨ (x = c ∧ (y = a ∨ y = d)) ∨
        (x = d ∧ (y = b ∨ y = c)) := by
    intro x y m q
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨hx, hy⟩, xy⟩ := m0
    have xm : x ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    have ym : y ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    rcases T.only _ (tri_mem h x y m) q with o | o | o | o <;> rw [o] at xm ym <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hx, Ne.symm hy, false_or]
        at xm ym <;>
      rcases xm with r | r <;> rcases ym with s | s
    all_goals first
      | exact absurd (r.trans s.symm) xy
      | exact Or.inl ⟨r, Or.inl s⟩
      | exact Or.inl ⟨r, Or.inr s⟩
      | exact Or.inr (Or.inl ⟨r, Or.inl s⟩)
      | exact Or.inr (Or.inl ⟨r, Or.inr s⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨r, Or.inl s⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨r, Or.inr s⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, Or.inl s⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, Or.inr s⟩))
  have p1 := bad i u (by simp [hi, hu, iu]) bu
  have p2 := bad i w (by simp [hi, hw, iw]) bw
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 nt ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hj, false_or] at m
  have pick : ∀ p q : Fin 5, (u = p ∨ u = q) → (w = p ∨ w = q) → (u = p ∧ w = q) ∨
      (u = q ∧ w = p) := by
    rintro p q (r | r) (s | s)
    · exact absurd (r.trans s.symm) uw
    · exact Or.inl ⟨r, s⟩
    · exact Or.inr ⟨r, s⟩
    · exact absurd (r.trans s.symm) uw
  have other : ∀ o p q : Fin 5, i = o → (j = a ∨ j = b ∨ j = c ∨ j = d) →
      (u = p ∨ u = q) → (w = p ∨ w = q) → j ≠ o ∧ j ≠ p ∧ j ≠ q := by
    intro o p q io _ pu pw
    refine ⟨fun e => ij (io.trans e.symm), fun e => ?_, fun e => ?_⟩
    · rcases pick p q pu pw with ⟨r, -⟩ | ⟨-, s⟩
      exacts [uj (r.trans e.symm), wj (s.trans e.symm)]
    · rcases pick p q pu pw with ⟨-, s⟩ | ⟨r, -⟩
      exacts [wj (s.trans e.symm), uj (r.trans e.symm)]
  have cases4 : (i = a ∧ (u = b ∨ u = c) ∧ (w = b ∨ w = c)) ∨
      (i = b ∧ (u = a ∨ u = d) ∧ (w = a ∨ w = d)) ∨
      (i = c ∧ (u = a ∨ u = d) ∧ (w = a ∨ w = d)) ∨
      (i = d ∧ (u = b ∨ u = c) ∧ (w = b ∨ w = c)) := by
    rcases p1 with ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ <;>
      rcases p2 with ⟨r', s'⟩ | ⟨r', s'⟩ | ⟨r', s'⟩ | ⟨r', s'⟩
    all_goals first
      | exact Or.inl ⟨r, s, s'⟩
      | exact Or.inr (Or.inl ⟨r, s, s'⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨r, s, s'⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, s, s'⟩))
      | exact absurd (r.symm.trans r') ab
      | exact absurd (r'.symm.trans r) ab
      | exact absurd (r.symm.trans r') ac
      | exact absurd (r'.symm.trans r) ac
      | exact absurd (r.symm.trans r') ad
      | exact absurd (r'.symm.trans r) ad
      | exact absurd (r.symm.trans r') bc
      | exact absurd (r'.symm.trans r) bc
      | exact absurd (r.symm.trans r') bd
      | exact absurd (r'.symm.trans r) bd
      | exact absurd (r.symm.trans r') cd
      | exact absurd (r'.symm.trans r) cd
  rcases cases4 with ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩
  · obtain ⟨n1, n2, n3⟩ := other a b c r m pu pw
    have jd : j = d := by
      rcases m with q | q | q | q
      exacts [absurd q n1, absurd q n2, absurd q n3, q]
    rw [r, jd]
    rw [r, jd] at J
    refine ca ?_
    rcases pick b c pu pw with ⟨s, t⟩ | ⟨s, t⟩ <;> rw [s, t] at J <;> linarith
  · obtain ⟨n1, n2, n3⟩ := other b a d r m pu pw
    have jc : j = c := by
      rcases m with q | q | q | q
      exacts [absurd q n2, absurd q n1, q, absurd q n3]
    rw [r, jc]
    exact cb
  · obtain ⟨n1, n2, n3⟩ := other c a d r m pu pw
    have jb : j = b := by
      rcases m with q | q | q | q
      exacts [absurd q n2, q, absurd q n1, absurd q n3]
    rw [r, jb, Finset.pair_comm, add_comm]
    exact cb
  · obtain ⟨n1, n2, n3⟩ := other d b c r m pu pw
    have ja : j = a := by
      rcases m with q | q | q | q
      exacts [q, absurd q n2, absurd q n3, absurd q n1]
    rw [r, ja, Finset.pair_comm, add_comm]
    rw [r, ja] at J
    refine ca ?_
    -- `J_d > 0` implies `J_a > 0`
    have hdb : v {h, d, b} = v {h, b, d} := by
      rw [Finset.pair_comm]
    have hdc : v {h, d, c} = v {h, c, d} := by rw [Finset.pair_comm]
    have J' : 0 < 2 * v {h, b, d} + 2 * v {h, c, d} + v {h, a} + v {a, d} - 3 * v {h, d} - 2 := by
      rcases pick b c pu pw with ⟨s, t⟩ | ⟨s, t⟩ <;> rw [s, t, hdb, hdc, Finset.pair_comm d a] at J
        <;> linarith
    have N := zn H T.nodup
    have Eab := N.Eab
    have Eac := N.Eac
    have Ebd := N.Ebd
    have Ecd := N.Ecd
    have f := N.f
    have le2 := T.le2
    have lecd := T.lecd
    linarith

theorem ljF (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d) :
    2 * lv v h + v {a, d} ≤ v {h, a} + v {h, d} ∧
    2 * lv v h + v {b, c} ≤ v {h, b} + v {h, c} := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  obtain ⟨x, y⟩ := PG.ljG (cut_game H T) (cut_bad H T)
  rw [cut_lv H T, cut_pair n ad, cut_pair n ha, cut_pair n hd] at x
  rw [cut_lv H T, cut_pair n bc, cut_pair n hb, cut_pair n hc] at y
  exact ⟨x, y⟩

theorem j4F (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d) :
    2 * Ex v h {h, a, c} + 3 * Ex v h {h, b, d} ≤
      3 * Ex v h {h, a, b} + (v {h, a} + v {h, d} - v {a, d} - 2 * lv v h) ∧
    3 * Ex v h {h, a, c} + 2 * Ex v h {h, b, d} ≤
      3 * Ex v h {h, a, b} + (v {h, b} + v {h, c} - v {b, c} - 2 * lv v h) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  obtain ⟨x, y⟩ := PG.j4 (cut_game H T) (cut_bad H T)
  obtain ⟨e1, e2, e3⟩ := cut_exs H T
  rw [e1, e2, e3, cut_lv H T, cut_pair n ad, cut_pair n ha, cut_pair n hd] at x
  rw [e1, e2, e3, cut_lv H T, cut_pair n bc, cut_pair n hb, cut_pair n hc] at y
  exact ⟨x, y⟩

/-- [J.3] for the couple `(hab, hac)`: on `U` or `G1`. -/
theorem tbPa4 (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d) {x : Fin 5 → ℝ}
    (t : TB v h a b c d x) : x ∈ Upp4 v h a b c d ∩ {y | v {a, d} ≤ y a + y d ∧ v {b, c} ≤ y b + y c} := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := factsG H T
  obtain ⟨ja, jb⟩ := ljF H T
  have e1 := T.le1
  have e2 := T.le2
  have sg := T.sig
  have e0 := T.bbd
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Eac := F.Eac
  have tot : x h + x a + x b + x c + x d = 1 := (sum5 x n).symm.trans (t.imp.1.trans H.univ)
  have k0 := t.k0
  have al0 := t.al0
  have mu0 := t.mu0
  have pw := t.pw
  have qw := t.qw
  have bce := t.bc
  unfold Lc at mu0
  obtain ⟨k, hk⟩ : ∃ w, w = x h - lv v h := ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ w, w = x a + x h - v {h, a} := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ w, w = x b + x h - v {h, b} := ⟨_, rfl⟩
  have kk : 0 ≤ k := by linarith
  have ale : al ≤ Ex v h {h, a, c} - k := by linarith
  have al0' : 0 ≤ al := by linarith
  have rc : x c + x h - v {h, c} = be - (Ex v h {h, a, b} - Ex v h {h, a, c}) := by linarith
  have rc' : be - (Ex v h {h, a, b} - Ex v h {h, a, c}) =
      (Ex v h {h, a, c} + 3 * k - al) / 2 := by linarith
  have rc0 : 0 ≤ be - (Ex v h {h, a, b} - Ex v h {h, a, c}) := by rw [rc']; linarith
  have be0 : 0 ≤ be := by linarith
  have mU : x ∈ Upp4 v h a b c d := by
    refine ⟨t.imp, k, al, be, be - (Ex v h {h, a, b} - Ex v h {h, a, c}), 0,
      Or.inl ⟨kk, al0', be0, rc0, le_rfl, by linarith, ?_⟩, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
    rcases le_or_gt (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) k with s | s
    · refine Or.inl ⟨s, by linarith, by linarith, (max_eq_right rc0).symm,
        (max_eq_left (by linarith)).symm⟩
    · exact Or.inr ⟨s.le, Or.inl ⟨rfl, rfl, by linarith⟩⟩
  exact ⟨mU, qw, by linarith⟩

/-- [J.3] for the couple `(hab, hbd)`: on `U`, or on `G2` when `be <= B - sigma + k`. -/
theorem tbPb4 (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d) {x : Fin 5 → ℝ}
    (t : TB v h b a d c x)
    (on : Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ x h - lv v h ∨
      x b + x h - v {h, b} ≤ Ex v h {h, a, b} - Ex v h {h, a, c} -
        (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (x h - lv v h)) :
    x ∈ Upp4 v h a b c d ∩ {y | v {a, d} ≤ y a + y d ∧ v {b, c} ≤ y b + y c} := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := factsG H T
  obtain ⟨ja, jb⟩ := ljF H T
  have e1 := T.le1
  have e2 := T.le2
  have sg := T.sig
  have e0 := T.bbd
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Ebd := F.Ebd
  have tot : x h + x a + x b + x c + x d = 1 := (sum5 x n).symm.trans (t.imp.1.trans H.univ)
  have k0 := t.k0
  have al0 := t.al0
  have mu0 := t.mu0
  have pw := t.pw
  have qw := t.qw
  have bce := t.bc
  have hba : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  unfold Lc at mu0
  rw [hba] at mu0 bce
  obtain ⟨k, hk⟩ : ∃ w, w = x h - lv v h := ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ w, w = x a + x h - v {h, a} := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ w, w = x b + x h - v {h, b} := ⟨_, rfl⟩
  have kk : 0 ≤ k := by linarith
  have bee : be ≤ Ex v h {h, b, d} - k := by linarith
  have be0 : 0 ≤ be := by linarith
  have rd : x d + x h - v {h, d} = al - (Ex v h {h, a, b} - Ex v h {h, b, d}) := by linarith
  have rd' : al - (Ex v h {h, a, b} - Ex v h {h, b, d}) =
      (Ex v h {h, b, d} + 3 * k - be) / 2 := by linarith
  have rd0 : 0 ≤ al - (Ex v h {h, a, b} - Ex v h {h, b, d}) := by rw [rd']; linarith
  have al0' : 0 ≤ al := by linarith
  have mU : x ∈ Upp4 v h a b c d := by
    refine ⟨t.imp, k, al, be, 0, al - (Ex v h {h, a, b} - Ex v h {h, b, d}),
      Or.inl ⟨kk, al0', be0, le_rfl, rd0, by linarith, ?_⟩, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
    rcases le_or_gt (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) k with s | s
    · refine Or.inl ⟨s, by linarith, by linarith, (max_eq_left (by linarith)).symm,
        (max_eq_right rd0).symm⟩
    · have w : be ≤ Ex v h {h, a, b} - Ex v h {h, a, c} -
          (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + k := by
        rcases on with o | o <;> linarith
      exact Or.inr ⟨s.le, Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩)⟩
  exact ⟨mU, by linarith, qw⟩

theorem b2C (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (K : Set (Fin 5 → ℝ)) (s1 : Upp4 v h a b c d ∩ Cut v h ⊆ K) (zK : z ∉ K)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (lz : Lev v h (z h))
    (uns0 : z h - lv v h < Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ∨
      z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c} ∨
      z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d})
    (ka kb : ℝ)
    (hka : ka = v {h, a} + v {h, d} - v {a, d} - 2 * lv v h)
    (hkb : kb = v {h, b} + v {h, c} - v {b, c} - 2 * lv v h)
    (ka0 : 0 ≤ ka) (kb0 : 0 ≤ kb)
    (J4a : 2 * Ex v h {h, a, c} + 3 * Ex v h {h, b, d} ≤ 3 * Ex v h {h, a, b} + ka)
    (J4b : 3 * Ex v h {h, a, c} + 2 * Ex v h {h, b, d} ≤ 3 * Ex v h {h, a, b} + kb)
    (ca : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 →
      Ex v h {h, a, c} ≤ z h - lv v h + (z h + z a - v {h, a}))
    (cb : Ex v h {h, b, d} ≤ z h - lv v h + (z h + z b - v {h, b}) ∨
      (z h - lv v h < Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ∧
        Ex v h {h, a, b} - Ex v h {h, a, c} -
          (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (z h - lv v h)
            ≤ z h + z b - v {h, b}) ∨ 2 * Ex v h {h, b, d} ≤ kb) :
    ∃ x ∈ K, VNM.Dominates v x z := by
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
  rw [← hD, ← he, ← he'] at J4a J4b cb
  rw [← he] at ca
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
    exact s1 ⟨⟨hz, k0, sa, sb, sc, sd, I, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩, cutF4 H T (fun _ => P2 a d ad) (P2 b c bc)⟩
  -- a point of the upper pieces with excesses above `sig`
  have finish : ∀ eta al be ga de : ℝ, 0 < eta → InUp4 D e e' r (k0 + eta) al be ga de →
      (0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 →
        2 * (k0 + eta) - ka ≤ al + de) →
      2 * (k0 + eta) - kb ≤ be + ga →
      (sa + eta < al ∧ sb + eta < be ∧ al + be ≤ D + (k0 + eta)) ∨
      (sa + eta < al ∧ sc + eta < ga ∧ al + ga ≤ e + (k0 + eta)) ∨
      (sb + eta < be ∧ sd + eta < de ∧ be + de ≤ e' + (k0 + eta)) ∨
      (sc + eta < ga ∧ sd + eta < de ∧ ga + de ≤ (k0 + eta) + r) →
      ∃ x ∈ K, VNM.Dominates v x z := by
    intro eta al be ga de eta0 I cA cB way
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
    have xk : x ∈ K := s1 ⟨mx, cutF4 H T (fun J => by rw [xa, xd]; linarith [cA J])
      (by rw [xb, xc]; linarith)⟩
    refine ⟨x, xk, ?_⟩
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
          ∃ x ∈ K, VNM.Dominates v x z := by
        intro eta eta0 sm way
        obtain ⟨al, hal⟩ : ∃ w, w = sa + 2 * eta := ⟨_, rfl⟩
        obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e) - al) / 2 := ⟨_, rfl⟩
        rw [← hal, ← hbe] at way
        have I := upU (k0 + eta) al be (be - (D - e)) 0 (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (max_eq_right (by linarith)).symm
          (max_eq_left (by linarith)).symm (by linarith)
        refine finish eta _ _ _ _ eta0 I (fun J => by have := ca J; linarith) (by rcases cb with q | ⟨q1, q2⟩ | q <;> linarith) ?_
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
          ∃ x ∈ K, VNM.Dominates v x z := by
        intro eta eta0 sm way
        obtain ⟨be, hbe⟩ : ∃ w, w = sb + 2 * eta := ⟨_, rfl⟩
        obtain ⟨al, hal⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e') - be) / 2 := ⟨_, rfl⟩
        rw [← hbe, ← hal] at way
        have I := upU (k0 + eta) al be 0 (al - (D - e')) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (max_eq_left (by linarith)).symm
          (max_eq_right (by linarith)).symm (by linarith)
        refine finish eta _ _ _ _ eta0 I (fun J => by have := ca J; linarith) (by rcases cb with q | ⟨q1, q2⟩ | q <;> linarith) ?_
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
        ∃ x ∈ K, VNM.Dominates v x z := by
      intro eta eta0 sm sm2 way
      obtain ⟨al, hal⟩ : ∃ w, w = sa + 2 * eta := ⟨_, rfl⟩
      obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e) - al) / 2 := ⟨_, rfl⟩
      rw [← hal, ← hbe] at way
      have I := low (k0 + eta) al be (be - (D - e)) 0 (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (Or.inl ⟨rfl, rfl, by linarith⟩)
      refine finish eta _ _ _ _ eta0 I (fun J => by have := ca J; linarith) (by rcases cb with q | ⟨q1, q2⟩ | q <;> linarith) ?_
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
      ∃ x ∈ K, VNM.Dominates v x z := by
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
        ∃ x ∈ K, VNM.Dominates v x z := by
      intro eta eta0 sm sm2 way
      have I := low (k0 + eta) (al0 + eta / 2) (sb + 2 * eta) 0 (al0 + eta / 2 - (D - e'))
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩))
      refine finish eta _ _ _ _ eta0 I (fun J => by have := ca J; linarith) (by rcases cb with q | ⟨q1, q2⟩ | q <;> linarith) ?_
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
      refine finish eta _ _ _ _ x1 I (fun J => by have := ca J; linarith) (by rcases cb with q | ⟨q1, q2⟩ | q <;> linarith) (Or.inr (Or.inr (Or.inl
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
    exact finish eta _ _ _ _ x1 I (fun J => by have := ca J; linarith) (by rcases cb with q | ⟨q1, q2⟩ | q <;> linarith) (Or.inr (Or.inr (Or.inl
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
        exact finish eta _ _ _ _ x1 I (fun J => by have := ca J; linarith) (by rcases cb with q | ⟨q1, q2⟩ | q <;> linarith) (Or.inr (Or.inr (Or.inr
          ⟨by linarith, by linarith, by linarith⟩)))
      obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (k0 + r - sc - sd) (e - k0)
        (by linarith) (by linarith) (by linarith)
      have I := low (k0 + eta) (e + (k0 + eta) - (sc + 2 * eta))
        (D - e + 2 * (k0 + eta) - (k0 + eta + r - (sc + 2 * eta))) (sc + 2 * eta)
        (k0 + eta + r - (sc + 2 * eta)) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by ring)
        (Or.inr (Or.inr (Or.inl ⟨by ring, by ring, by linarith, by linarith⟩)))
      exact finish eta _ _ _ _ x1 I (fun J => by have := ca J; linarith) (by rcases cb with q | ⟨q1, q2⟩ | q <;> linarith) (Or.inr (Or.inr (Or.inr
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
    exact finish eta _ _ _ _ x1 I (fun J => by have := ca J; linarith) (by rcases cb with q | ⟨q1, q2⟩ | q <;> linarith) (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  · -- `D_S > 0`
    obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (e + k0 - sa - sc) 1
      (by linarith) DS one_pos
    have I := Fpt (k0 + eta) (e + (k0 + eta) - (sa + 2 * eta)) (by linarith) (by linarith)
      (by linarith) (by linarith)
    exact finish eta _ _ _ _ x1 I (fun J => by have := ca J; linarith) (by rcases cb with q | ⟨q1, q2⟩ | q <;> linarith) (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))

/-- **A cut four-cycle player with `sigma > 0`.**  The only lowered threshold is at the fifth
players `c`, `d`, from `l_h + max(E_hcd, sigma)` on.  Demands on the partners `a`, `b`. -/
theorem fourG_cut (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d)
    (h1 : Arm v h (lv v h))
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c})
    (K : Set (Fin 5 → ℝ)) (s1 : Upp4 v h a b c d ∩ Cut v h ⊆ K)
    (s2 : PG.Low v h a b c d ⊆ K) (s3 : ZK v h a b c d ⊆ K)
    (paa : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 →
      PaP v h a b c d K)
    (pab : 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2 →
      PaP v h b a d c K)
    (sra : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 →
      SrvP v h a b c d K)
    (srb : 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2 →
      SrvP v h b a d c K) :
    PropsT v h K (fun j t => Thr v h j t ∨ ((j = c ∨ j = d) ∧ lv v h + Ex v h {h, c, d} ≤ t ∧
      lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) ≤ t)) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := zdata4 H T h5a h5b h5c
    (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) (by linarith)
  have D := Z.D
  have H' := cut_game H T
  have lv' := cut_lv H T
  have imp' := cut_imp (v := v) T
  have F := factsG H T
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have lecd := T.lecd
  have bcd := T.bcd
  have bac := T.bac
  have sg := T.sig
  obtain ⟨ka0', kb0'⟩ := ljF H T
  obtain ⟨J4a, J4b⟩ := j4F H T
  have hba : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  have La : Lc v h a b c d = lv v h + Ex v h {h, a, c} := by
    have := F.f3
    have := F.dD
    have := F.Eac
    have := F.Eab
    unfold Lc; linarith
  have Lb : Lc v h b a d c = lv v h + Ex v h {h, b, d} := by
    have := F.f3
    have := F.dD
    have := F.Ebd
    have := F.Eab
    unfold Lc; rw [hba]; linarith
  have na : [h, a, b, c, d].Nodup := n
  have nb : [h, b, a, d, c].Nodup := by
    simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
  have tbA : ∀ x, TB v h a b c d x → x ∈ K := fun x t => by
    obtain ⟨m, q1, q2⟩ := tbPa4 H T t
    exact s1 ⟨m, cutF4 H T (fun _ => q1) q2⟩
  have tbB : ∀ x, TB v h b a d c x → (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}
        ≤ x h - lv v h ∨
      x b + x h - v {h, b} ≤ Ex v h {h, a, b} - Ex v h {h, a, c} -
        (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (x h - lv v h)) → x ∈ K :=
    fun x t on => by
      obtain ⟨m, q1, q2⟩ := tbPb4 H T t on
      exact s1 ⟨m, cutF4 H T (fun _ => q1) q2⟩
  obtain ⟨ka, hka⟩ : ∃ w, w = v {h, a} + v {h, d} - v {a, d} - 2 * lv v h := ⟨_, rfl⟩
  obtain ⟨kb, hkb⟩ : ∃ w, w = v {h, b} + v {h, c} - v {b, c} - 2 * lv v h := ⟨_, rfl⟩
  rw [← hka] at J4a
  rw [← hkb] at J4b
  have ka0 : 0 ≤ ka := by linarith
  have kb0 : 0 ≤ kb := by linarith
  have notb : ¬ 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2 →
      2 * Ex v h {h, b, d} ≤ kb := fun J => by
    have := F.f3
    have := F.dD
    have := F.Ebd
    have := F.Eab
    rw [hba] at J
    linarith [not_lt.1 J]
  have sub : ∀ z : Fin 5 → ℝ, (∃ x ∈ K, VNM.Dominates v x z) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
  have zfin : ∀ (z x : Fin 5 → ℝ), x ∈ ZK v h a b c d → VNM.Dominates v x z →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z x xm q => ⟨x, Or.inl (s3 xm), q⟩
  refine ⟨fun z hz zK _ nl => ?_, fun j jh z hz zK _ zj lz lj nt => ?_,
    fun S Sc hS z hz zK _ P2 lz _ ns => ?_, ?_⟩
  · -- (L)
    obtain ⟨x, xm, q⟩ := PG.lowerGM H' (cut_bad H T) z (imp'.symm ▸ hz)
      (fun q => zK (s2 (cut_Low H T ▸ q))) (fun l => nl ((lev_lv h).mono (lv' ▸ lv_le h _ l)))
    rw [cut_Low H T] at xm
    exact ⟨x, Or.inl (s2 xm), cut_dom T q⟩
  · -- (B1)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have m' : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    have nt1 : ¬ Thr v h j (z h) := fun a' => nt (Or.inl a')
    have thr : (j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) →
        (j = b ∨ j = c → lv v h + Ex v h {h, b, d} ≤ z h) →
        lv v h + Ex v h {h, c, d} ≤ z h →
        lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) ≤ z h →
        Thr v h j (z h) := by
      intro ca cb big big2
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
    have zj0 := z0 j
    have fin : ∀ (y : ℝ) (x : Fin 5 → ℝ), x ∈ ZK v h a b c d → x h = y → x j = v {h, j} - y →
        z h < y → y < v {h, j} - z j → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro y x xm xh xj y1 y4
      refine zfin z x xm (dom_pair (p := h) (q := j) (Ne.symm jh) ?_ ?_ ?_)
      all_goals linarith
    have pick : z h < lv v h + Ex v h {h, c, d} → ∃ y, z h < y ∧
        y < lv v h + Ex v h {h, c, d} ∧ y < v {h, j} - z j := by
      intro zr
      obtain ⟨y, y1, y2⟩ := exists_between (lt_min zr (show z h < v {h, j} - z j by linarith))
      exact ⟨y, y1, y2.trans_le (min_le_left _ _), y2.trans_le (min_le_right _ _)⟩
    have sa := Z.sa
    have sb := Z.sb
    have sc := Z.sc
    have sd := Z.sd
    have X1 := Z.X1
    have Had : Ex v h {h, a, d} ≤ 0 := by linarith
    have Hbc : Ex v h {h, b, c} ≤ 0 := by linarith
    have up : ∀ cap : ℝ, z h - lv v h < cap → ∃ k, 0 ≤ k ∧ k < cap ∧ z h - lv v h < k ∧
        k < v {h, j} - z j - lv v h := by
      intro cap cl
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min cl (show z h - lv v h < v {h, j} - z j - lv v h by linarith))
      exact ⟨k, by linarith, k2.trans_le (min_le_left _ _), k1, k2.trans_le (min_le_right _ _)⟩
    obtain ⟨D, hD⟩ : ∃ w, w = Ex v h {h, a, b} := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ w, w = Ex v h {h, a, c} := ⟨_, rfl⟩
    obtain ⟨e', he'⟩ : ∃ w, w = Ex v h {h, b, d} := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ w, w = Ex v h {h, c, d} := ⟨_, rfl⟩
    have mk : ∀ k al be ga de : ℝ, PG.InUp D e e' r k al be ga de →
        ∃ x ∈ Upp4 v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
          x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
          x d = v {h, d} - (lv v h + k) + de := by
      intro k al be ga de I
      rw [hD, he, he', hr] at I
      exact mk4 H T k al be ga de (Or.inl I)
    have dom : ∀ (x : Fin 5 → ℝ) (k : ℝ), x ∈ Upp4 v h a b c d → x ∈ Cut v h →
        x h = lv v h + k → x j = v {h, j} - (lv v h + k) → h ≠ j → z h - lv v h < k →
        k < v {h, j} - z j - lv v h → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro x k mx cx xh xj hj k1 k2
      exact sub z ⟨x, s1 ⟨mx, cx⟩, dom_pair hj (by rw [xh, xj]; linarith)
        (by rw [xh]; linarith) (by rw [xj]; linarith)⟩
    rcases m' with rj | rj | rj | rj
    · by_cases low : z h < lv v h + Ex v h {h, a, c}
      · by_cases J : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2
        · rw [rj] at zj lj
          refine sub z (pair_pts H na J z L (lv_le _ _ lj) (by rw [La]; exact low) zj K
            (fun y ly yL yw _ => ?_) (paa J))
          obtain ⟨x, t, q1, q2⟩ := tb_pt H na y ly yL yw
          exact ⟨x, tbA x t, q1, q2⟩
        rw [← he] at low
        rw [← hD, ← he] at e1
        rw [← he, ← he'] at e2
        rw [← he'] at e0
        rw [← hD, ← he, ← he'] at sg
        rw [← hD, ← he, ← he'] at J4a
        rw [← hD, ← he, ← he'] at J4b
        obtain ⟨k, k0, kc, k1, k2⟩ := up e (by linarith)
        obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * k + (D - e)) / 2 := ⟨_, rfl⟩
        have I : PG.InUp D e e' r k 0 be (be - (D - e)) 0 := by
          refine ⟨k0, le_rfl, by linarith, by linarith, le_rfl, by linarith, ?_⟩
          rcases le_or_gt (e + e' - D) k with s | s
          · refine Or.inl ⟨s, kc.le, by linarith, (max_eq_right (by linarith)).symm,
              (max_eq_left (by linarith)).symm⟩
          · exact Or.inr ⟨s.le, Or.inl ⟨rfl, rfl, by linarith⟩⟩
        obtain ⟨x, mx, xh, xa, xb, xc, -⟩ := mk _ _ _ _ _ I
        have cx : x ∈ Cut v h := cutF4 H T (fun c' => (J c').elim) (by rw [xb, xc]; linarith)
        rw [← rj] at xa
        exact dom x k mx cx xh (by rw [xa]; ring) (rj ▸ ha) k1 k2
      have ca := not_lt.1 low
      have big2 : lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) ≤ z h := by
        linarith
      by_cases zr : z h < lv v h + Ex v h {h, c, d}
      · obtain ⟨y, y1, y3, y4⟩ := pick zr
        obtain ⟨x, xm, q1, q2, -⟩ := mem_Z4 H Z (y - lv v h) 0 (y - lv v h + Ex v h {h, a, c})
          (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith)
        exact fin y x xm (by linarith) (by rw [rj]; linarith) y1 y4
      refine (nt1 (thr (fun _ => ca) (fun q => ?_) (not_lt.1 zr) big2)).elim
      rcases q with q | q
      · exact absurd (rj.symm.trans q) ab
      · exact absurd (rj.symm.trans q) ac
    · by_cases low : z h < lv v h + Ex v h {h, b, d}
      · by_cases J : 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2
        · rw [rj] at zj lj
          refine sub z (pair_pts H nb J z L (lv_le _ _ lj) (by rw [Lb]; exact low) zj K
            (fun y ly yL yw _ => ?_) (pab J))
          by_cases s : y - lv v h < Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} -
              (Ex v h {h, a, b} - Ex v h {h, a, c})
          · rw [← hD, ← he] at e1
            rw [← he, ← he'] at e2
            rw [← he'] at e0
            rw [← hD, ← he, ← he'] at sg s
            rw [← hD, ← he, ← he'] at J4a
            rw [← hD, ← he, ← he'] at J4b
            have I : PG.InUp D e e' r (y - lv v h) (e + (y - lv v h)) 0 0
                (D - e + 2 * (y - lv v h)) :=
              ⟨by linarith, by linarith, le_rfl, le_rfl, by linarith, by ring,
                Or.inr ⟨by linarith, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, by linarith,
                  by linarith⟩))⟩⟩
            obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk _ _ _ _ _ I
            have cx : x ∈ Cut v h := cutF4 H T (fun _ => by rw [xa, xd]; linarith)
              (by rw [xb, xc]; linarith)
            exact ⟨x, s1 ⟨mx, cx⟩, by rw [xh]; ring, by rw [xb]; ring⟩
          · obtain ⟨x, t, q1, q2⟩ := tb_pt H nb y ly yL yw
            refine ⟨x, tbB x t (Or.inr ?_), q1, q2⟩
            rw [q1, q2]; linarith
        have kap := notb J
        rw [← he'] at low kap
        rw [← hD, ← he] at e1
        rw [← he, ← he'] at e2
        rw [← he'] at e0
        rw [← hD, ← he, ← he'] at sg
        rw [← hD, ← he, ← he'] at J4a
        rw [← hD, ← he, ← he'] at J4b
        obtain ⟨k, k0, kc, k1, k2⟩ := up e' (by linarith)
        have point : ∃ al ga de : ℝ, PG.InUp D e e' r k al 0 ga de ∧ ga = 0 ∧
            2 * k - ka ≤ al + de := by
          rcases le_or_gt (e + e' - D) k with s | s
          · refine ⟨(D + 3 * k + (D - e')) / 2, 0, (D + 3 * k + (D - e')) / 2 - (D - e'),
              ⟨k0, by linarith, le_rfl, le_rfl, by linarith, by linarith, Or.inl ⟨s, by linarith,
                by linarith, (max_eq_left (by linarith)).symm,
                (max_eq_right (by linarith)).symm⟩⟩, rfl, by linarith⟩
          rcases le_or_gt (2 * (e + e' - D) - e') k with t | t
          · exact ⟨(D + 3 * k + (D - e')) / 2, 0, (D + 3 * k + (D - e')) / 2 - (D - e'),
              ⟨k0, by linarith, le_rfl, le_rfl, by linarith, by linarith, Or.inr ⟨s.le,
                Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩)⟩⟩, rfl, by linarith⟩
          · exact ⟨e + k, 0, D - e + 2 * k, ⟨k0, by linarith, le_rfl, le_rfl, by linarith,
              by linarith, Or.inr ⟨s.le, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, by linarith,
                by linarith⟩))⟩⟩, rfl, by linarith⟩
        obtain ⟨al, ga, de, I, ga0, cA⟩ := point
        obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk _ _ _ _ _ I
        have cx : x ∈ Cut v h := cutF4 H T (fun _ => by rw [xa, xd]; linarith)
          (by rw [xb, xc, ga0]; linarith)
        rw [← rj] at xb
        exact dom x k mx cx xh (by rw [xb]; ring) (rj ▸ hb) k1 k2
      have cb := not_lt.1 low
      have big2 : lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) ≤ z h := by
        linarith
      by_cases zr : z h < lv v h + Ex v h {h, c, d}
      · obtain ⟨y, y1, y3, y4⟩ := pick zr
        obtain ⟨x, xm, q1, -, q3, -⟩ := mem_Z4 H Z (y - lv v h) (Ex v h {h, a, b} + (y - lv v h))
          (y - lv v h - Ex v h {h, b, d}) (by linarith) (by linarith) (by linarith) le_rfl
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        exact fin y x xm (by linarith) (by rw [rj]; linarith) y1 y4
      refine (nt1 (thr (fun q => ?_) (fun _ => cb) (not_lt.1 zr) big2)).elim
      rcases q with q | q
      · exact absurd (q.symm.trans rj) ab
      · exact absurd (rj.symm.trans q) bd
    · by_cases low : z h < lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b})
      · rw [← hD, ← he] at e1
        rw [← he, ← he'] at e2
        rw [← he'] at e0
        rw [← hD, ← he, ← he'] at sg low
        rw [← hD, ← he, ← he'] at J4a
        rw [← hD, ← he, ← he'] at J4b
        obtain ⟨k, k0, kc, k1, k2⟩ := up (e + e' - D) (by linarith)
        have I : PG.InUp D e e' r k (e + k) (D - e) 0 (2 * k) :=
          ⟨k0, by linarith, by linarith, le_rfl, by linarith, by ring,
            Or.inr ⟨kc.le, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, by linarith, le_rfl⟩))⟩⟩
        obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk _ _ _ _ _ I
        have cx : x ∈ Cut v h := cutF4 H T (fun _ => by rw [xa, xd]; linarith)
          (by rw [xb, xc]; linarith)
        rw [← rj] at xc
        exact dom x k mx cx xh (by rw [xc]; ring) (rj ▸ hc) k1 k2
      have big2 := not_lt.1 low
      have zr : z h < lv v h + Ex v h {h, c, d} :=
        not_le.1 fun q => nt (Or.inr ⟨Or.inl rj, q, big2⟩)
      obtain ⟨y, y1, y3, y4⟩ := pick zr
      obtain ⟨x, xm, q1, -, -, q4, -⟩ := mem_Z4 H Z (y - lv v h)
        (Ex v h {h, a, c} + (y - lv v h)) 0
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [rj]; linarith) y1 y4
    · by_cases low : z h < lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b})
      · rw [← hD, ← he] at e1
        rw [← he, ← he'] at e2
        rw [← he'] at e0
        rw [← hD, ← he, ← he'] at sg low
        rw [← hD, ← he, ← he'] at J4a
        rw [← hD, ← he, ← he'] at J4b
        obtain ⟨k, k0, kc, k1, k2⟩ := up (e + e' - D) (by linarith)
        have I : PG.InUp D e e' r k (e - k) (D - e + 2 * k) (2 * k) 0 := by
          refine ⟨k0, by linarith, by linarith, by linarith, le_rfl, by ring, ?_⟩
          exact Or.inr ⟨kc.le, Or.inl ⟨rfl, by ring, by linarith⟩⟩
        obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk _ _ _ _ _ I
        have cx : x ∈ Cut v h := cutF4 H T (fun _ => by rw [xa, xd]; linarith)
          (by rw [xb, xc]; linarith)
        rw [← rj] at xd
        exact dom x k mx cx xh (by rw [xd]; ring) (rj ▸ hd) k1 k2
      have big2 := not_lt.1 low
      have zr : z h < lv v h + Ex v h {h, c, d} :=
        not_le.1 fun q => nt (Or.inr ⟨Or.inr rj, q, big2⟩)
      obtain ⟨y, y1, y3, y4⟩ := pick zr
      obtain ⟨mx, hmx⟩ : ∃ w, w = max (max 0 (y - lv v h + Ex v h {h, a, d}))
          (Ex v h {h, a, c} - (y - lv v h)) := ⟨_, rfl⟩
      have mx0 : 0 ≤ mx := hmx ▸ (le_max_left _ _).trans (le_max_left _ _)
      have mx1 : y - lv v h + Ex v h {h, a, d} ≤ mx :=
        hmx ▸ (le_max_right _ _).trans (le_max_left _ _)
      have mx4 : Ex v h {h, a, c} - (y - lv v h) ≤ mx := hmx ▸ le_max_right _ _
      have mx2 : mx ≤ Ex v h {h, a, b} - Ex v h {h, b, d} := by
        rw [hmx]; exact max_le (max_le (by linarith) (by linarith)) (by linarith)
      obtain ⟨x, xm, q1, -, -, -, q5⟩ := mem_Z4 H Z (y - lv v h) mx (2 * (y - lv v h))
        (by linarith) (by linarith) mx0 (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [rj]; linarith) y1 y4
  · -- (B2)
    have L := lv_le h _ (lz h)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    by_cases A1 : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 ∧
        z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c}
    · obtain ⟨J, u⟩ := A1
      refine sub z ?_
      have U0 : 0 < Lc v h a b c d - z h - (z h + z a - v {h, a}) := by rw [La]; linarith
      by_cases side : v {a, d} - z a ≤ v {h, d} - z h
      · exact joint_case_ge H na z hz P2 L U0 side K (fun x t _ => tbA x t) zK
      refine sra J z hz P2 (lv_le _ _ (lz a)) ?_ (not_le.1 side) zK
      have La' : Lc v a h b c d = Lc v h a b c d - v {h, d} + v {a, d} := by
        have c1 : ∀ x : Fin 5, ({a, h, x} : Finset (Fin 5)) = {h, a, x} := fun x =>
          Finset.insert_comm a h {x}
        unfold Lc; rw [c1, c1, Finset.pair_comm a h]; ring
      rw [La', Finset.pair_comm a h]; linarith [not_le.1 side]
    by_cases B1 : 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2 ∧
        z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d} ∧
        (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ z h - lv v h ∨
          z h + z b - v {h, b} < Ex v h {h, a, b} - Ex v h {h, a, c} -
            (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (z h - lv v h))
    · obtain ⟨J, u, w⟩ := B1
      refine sub z ?_
      have U0 : 0 < Lc v h b a d c - z h - (z h + z b - v {h, b}) := by rw [Lb]; linarith
      by_cases side : v {b, c} - z b ≤ v {h, c} - z h
      · obtain ⟨del, del0, dp⟩ : ∃ del : ℝ, 0 < del ∧ ∀ t, 0 ≤ t → t ≤ del →
            Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ z h - lv v h + t ∨
              z h + z b - v {h, b} + 2 * t ≤ Ex v h {h, a, b} - Ex v h {h, a, c} -
                (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (z h - lv v h + t) := by
          by_cases s : Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ z h - lv v h
          · exact ⟨1, one_pos, fun t t0 _ => Or.inl (by linarith)⟩
          have w' := w.resolve_left s
          exact ⟨_, sub_pos.2 w', fun t _ t1 => Or.inr (by linarith)⟩
        refine joint_case_del H nb z hz P2 L U0 side K del del0 (fun x t x1 x2 x3 => ?_) zK
        refine tbB x t ?_
        rcases dp (x h - z h) (by linarith) x3 with q | q
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      refine srb J z hz P2 (lv_le _ _ (lz b)) ?_ (not_le.1 side) zK
      have Lb' : Lc v b h a d c = Lc v h b a d c - v {h, c} + v {b, c} := by
        have c1 : ∀ x : Fin 5, ({b, h, x} : Finset (Fin 5)) = {h, b, x} := fun x =>
          Finset.insert_comm b h {x}
        unfold Lc; rw [c1, c1, Finset.pair_comm b h]; ring
      rw [Lb', Finset.pair_comm b h]; linarith [not_le.1 side]
    have ca : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 →
        Ex v h {h, a, c} ≤ z h - lv v h + (z h + z a - v {h, a}) :=
      fun J => not_lt.1 fun q => A1 ⟨J, q⟩
    by_cases uns : z h - lv v h < Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ∨
        z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c} ∨
        z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d}
    · have cb : Ex v h {h, b, d} ≤ z h - lv v h + (z h + z b - v {h, b}) ∨
          (z h - lv v h < Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ∧
            Ex v h {h, a, b} - Ex v h {h, a, c} -
              (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (z h - lv v h)
                ≤ z h + z b - v {h, b}) ∨ 2 * Ex v h {h, b, d} ≤ kb := by
        by_cases u : z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d}
        · by_cases J : 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c}
              - 3 * v {h, b} - 2
          · exact Or.inr (Or.inl ⟨not_le.1 fun q => B1 ⟨J, u, Or.inl q⟩,
              not_lt.1 fun q => B1 ⟨J, u, Or.inr q⟩⟩)
          · exact Or.inr (Or.inr (notb J))
        · exact Or.inl (not_lt.1 u)
      exact sub z (b2C H T z hz K s1 zK P2 (lz h) uns ka kb hka hkb ka0 kb0 J4a J4b ca cb)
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
    · obtain ⟨x, xm, xd⟩ := Z_upper4 H Z z hz (fun q => zK (s3 q)) L zr (P2 h a ha)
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

/-- The core serves the pairs with `c` and `d` from `l_h + E_hcd` on. -/
theorem fourG_pd (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d)
    (h1 : Arm v h (lv v h))
    (z : Fin 5 → ℝ) (lz : Lev v h (z h)) (big : lv v h + Ex v h {h, c, d} ≤ z h)
    (big2 : lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) ≤ z h)
    (w : Fin 5) (hw : w = c ∨ w = d) (hd : Thr v w h (z w))
    (hlt : z h + z w < v {h, w}) (hP : Pn v h w ≤ v {h, w}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd'⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have bcd := T.bcd
  have sg := T.sig
  have bbd := T.bbd
  have L := lv_le h _ lz
  have N := zn H n
  have f := three_f (v := v) n
  have D := (tnums H T).D
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [_root_.VNM.Tops.tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  have x1 := X_triple (v := v) h a b (show [h, a, b].Nodup by simp [ha, hb, ab])
  have x2 := X_triple (v := v) h a c (show [h, a, c].Nodup by simp [ha, hc, ac])
  have x3 := X_triple (v := v) h b d (show [h, b, d].Nodup by simp [hb, hd', bd])
  have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
  have good : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ≠ {h, a, b} →
      ({h, x, y} : Finset (Fin 5)) ≠ {h, a, c} → ({h, x, y} : Finset (Fin 5)) ≠ {h, b, d} →
      ({h, x, y} : Finset (Fin 5)) ≠ {h, c, d} → Ex v h {h, x, y} ≤ 0 := by
    intro x y m n1 n2 n3 n4
    refine not_lt.1 fun q => ?_
    rcases T.only _ (tri_mem h x y m) q with r | r | r | r
    exacts [n1 r, n2 r, n3 r, n4 r]
  have cpl : ∀ U U' : Finset (Fin 5), U.card = 3 → h ∈ U → U'.card = 3 → h ∈ U' →
      Couple h w U U' → (w ∈ U ∨ w ∈ U') → Lev v h (-X v h U) ∨ Lev v h (-X v h U') ∨
      X v h U + X v h U' + (∑ u ∈ Finset.univ.erase h, v {h, u} - 1) ≤ z h := by
    intro U U' cU mU cU' mU' cp side
    by_cases bU : 0 < Ex v h U
    swap
    · exact Or.inl (lev_of_good (not_lt.1 bU))
    by_cases bU' : 0 < Ex v h U'
    swap
    · exact Or.inr (Or.inl (lev_of_good (not_lt.1 bU')))
    refine Or.inr (Or.inr ?_)
    rw [S]
    have fin : Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) →
        X v h U + X v h U' + 3 * fv v h ≤ z h := fun q => by
      unfold Ex at q D
      linarith
    apply fin
    have k0 : 0 ≤ z h - lv v h := by linarith
    -- a couple of the two shared-partner kinds does not meet `w`
    have no : ∀ p x y : Fin 5, p ≠ h → w ≠ h → w ≠ p → (w = x ∨ w = y) → x ≠ y →
        x ≠ h → y ≠ h → x ≠ p → y ≠ p → U = {h, p, x} → U' = {h, p, y} → False := by
      intro p x y ph wh wp wxy xy xh yh xp yp eU eU'
      obtain ⟨-, cc⟩ := cp
      have pU : p ∈ U := by rw [eU]; simp
      have pU' : p ∈ U' := by rw [eU']; simp
      have both : w ∈ U → w ∈ U' → False := by
        intro q q'
        rw [eU] at q
        rw [eU'] at q'
        simp only [Finset.mem_insert, Finset.mem_singleton, wh, wp, false_or] at q q'
        exact xy (q.symm.trans q')
      rcases cc with c' | ⟨m1, m2⟩ | ⟨m1, m2⟩
      · exact Finset.disjoint_left.1 c' (Finset.mem_erase.2 ⟨ph, pU⟩)
          (Finset.mem_erase.2 ⟨ph, pU'⟩)
      · exact both m1 m2
      · rcases side with q | q
        exacts [m1 q, m2 q]
    have wh : w ≠ h := by rcases hw with r | r <;> rw [r] <;> exact Ne.symm (by assumption)
    have wa : w ≠ a := by
      rcases hw with r | r <;> rw [r]
      exacts [Ne.symm ac, Ne.symm ad]
    have wb : w ≠ b := by
      rcases hw with r | r <;> rw [r]
      exacts [Ne.symm bc, Ne.symm bd]
    have n1 : U = {h, a, b} → U' = {h, a, c} → w = c → False := fun e e' r =>
      no a b c (Ne.symm ha) wh wa (Or.inr r) bc (Ne.symm hb) (Ne.symm hc) (Ne.symm ab)
        (Ne.symm ac) e e'
    have n2 : U = {h, a, b} → U' = {h, b, d} → w = d → False := fun e e' r => by
      refine no b a d (Ne.symm hb) wh wb (Or.inr r) ad (Ne.symm ha) (Ne.symm hd') ab
        (Ne.symm bd) (by rw [e, Finset.pair_comm]) e'
    have n1' : U = {h, a, c} → U' = {h, a, b} → w = c → False := fun e e' r =>
      no a c b (Ne.symm ha) wh wa (Or.inl r) (Ne.symm bc) (Ne.symm hc) (Ne.symm hb) (Ne.symm ac)
        (Ne.symm ab) e e'
    have n2' : U = {h, b, d} → U' = {h, a, b} → w = d → False := fun e e' r => by
      refine no b d a (Ne.symm hb) wh wb (Or.inl r) (Ne.symm ad) (Ne.symm hd') (Ne.symm ha)
        (Ne.symm bd) ab e (by rw [e', Finset.pair_comm])
    -- and in those couples `w` is in neither triple
    have out : ∀ p q : Fin 5, w ≠ p → w ≠ q → w ∉ ({h, p, q} : Finset (Fin 5)) := by
      intro p q x y m
      simp only [Finset.mem_insert, Finset.mem_singleton, wh, x, y, or_self] at m
    have m1 : U = {h, a, b} → U' = {h, a, c} → False := fun e e' => by
      rcases hw with r | r
      · exact n1 e e' r
      · rw [e, e'] at side
        have wc : w ≠ c := by rw [r]; exact Ne.symm cd
        rcases side with q | q
        exacts [out a b wa wb q, out a c wa wc q]
    have m1' : U = {h, a, c} → U' = {h, a, b} → False := fun e e' => by
      rcases hw with r | r
      · exact n1' e e' r
      · rw [e, e'] at side
        have wc : w ≠ c := by rw [r]; exact Ne.symm cd
        rcases side with q | q
        exacts [out a c wa wc q, out a b wa wb q]
    have m2 : U = {h, a, b} → U' = {h, b, d} → False := fun e e' => by
      rcases hw with r | r
      · rw [e, e'] at side
        have wd : w ≠ d := by rw [r]; exact cd
        rcases side with q | q
        exacts [out a b wa wb q, out b d wb wd q]
      · exact n2 e e' r
    have m2' : U = {h, b, d} → U' = {h, a, b} → False := fun e e' => by
      rcases hw with r | r
      · rw [e, e'] at side
        have wd : w ≠ d := by rw [r]; exact cd
        rcases side with q | q
        exacts [out b d wb wd q, out a b wa wb q]
      · exact n2' e e' r
    rcases T.only U (mem U cU mU) bU with r | r | r | r <;>
      rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r' | r'
    all_goals first
      | exact absurd (r.trans r'.symm) cp.1
      | exact (m1 r r').elim
      | exact (m1' r r').elim
      | exact (m2 r r').elim
      | exact (m2' r r').elim
      | (rw [r, r']; linarith)
  have Ead := N.Ead
  have Ebc := N.Ebc
  have x4 := X_triple (v := v) h a d (show [h, a, d].Nodup by simp [ha, hd', ad])
  have x5 := X_triple (v := v) h b c (show [h, b, c].Nodup by simp [hb, hc, bc])
  have x6 := X_triple (v := v) h a c (show [h, a, c].Nodup by simp [ha, hc, ac])
  rcases hw with r | r
  · have nod : [h, c, a, b, d].Nodup := by
      simp [hc, ha, hb, hd', Ne.symm ac, Ne.symm bc, cd, ab, ad, bd]
    have g : Ex v h {h, a, d} ≤ 0 := good a d (by simp [ha, hd', ad])
      (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd', Ne.symm ad, Ne.symm bd]))
      (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd', Ne.symm ad, Ne.symm cd]))
      (tri_ne_of_mem (x := a) (by simp) (by simp [Ne.symm ha, ab, ad]))
      (tri_ne_of_mem (x := a) (by simp) (by simp [Ne.symm ha, ac, ad]))
    rw [r] at hd hlt hP cpl
    refine lemmaPj3 H z (p := h) (w := c) (q := a) (b := b) (c := d) nod lz (h1.mono L) cpl ?_ hd
      hlt hP
    unfold Ex at D le1 le2 g sg lecd big big2 bcd
    linarith
  · have nod : [h, d, a, b, c].Nodup := by
      simp [hd', ha, hb, hc, Ne.symm ad, Ne.symm bd, Ne.symm cd, ab, ac, bc]
    have g : Ex v h {h, b, c} ≤ 0 := good b c (by simp [hb, hc, bc])
      (tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]))
      (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]))
      (tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm bc, cd]))
      (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]))
    rw [r] at hd hlt hP cpl
    refine lemmaPj3 H z (p := h) (w := d) (q := a) (b := b) (c := c) nod lz (h1.mono L) cpl ?_ hd
      hlt hP
    unfold Ex at D le1 le2 g sg lecd big big2 bcd
    linarith

#print axioms fourG_cut
#print axioms fourG_pd

end FG

end VNM.Tops
