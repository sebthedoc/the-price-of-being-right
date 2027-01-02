import CutP0
import TypeG5

/-!
[J.4], [J.5] and [J.6] for a P player with `sigma > 0` under the cuts.
-/

set_option maxHeartbeats 8000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace PG

theorem ljG (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) :
    2 * lv v h + v {a, d} ≤ v {h, a} + v {h, d} ∧
    2 * lv v h + v {b, c} ≤ v {h, b} + v {h, c} := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
  have t1 := (t_bounds H n3).2
  have two : ∀ i j : Fin 5, i ≠ j → 7/25 ≤ v {i, j} ∧ v {i, j} ≤ 7/20 :=
    fun i j h => H.two _ (Finset.card_pair h)
  have w1 := two h a ha
  have w2 := two h b hb
  have w3 := two h c hc
  have w4 := two h d hd
  have x1 := two a d ad
  have x2 := two b c bc
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  constructor <;> linarith

/-- The joint couples of a P player: `(hab, hac)` with fifth `d`, `(hab, hbd)` with fifth `c`. -/
theorem cut_p {h a b c d : Fin 5} (T : BadG v h a b c d) {i j : Fin 5} (C : CutP v h i j) :
    (i = a ∧ j = d) ∨ (i = b ∧ j = c) := by
  obtain ⟨u, w, n, bu, bw, -⟩ := C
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
      (x = a ∧ (y = b ∨ y = c)) ∨ (x = b ∧ (y = a ∨ y = d)) ∨ (x = c ∧ y = a) ∨
        (x = d ∧ y = b) := by
    intro x y m q
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨hx, hy⟩, xy⟩ := m0
    have xm : x ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    have ym : y ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    rcases T.only _ (tri_mem h x y m) q with o | o | o <;> rw [o] at xm ym <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hx, Ne.symm hy, false_or]
        at xm ym <;>
      rcases xm with r | r <;> rcases ym with s | s
    all_goals first
      | exact absurd (r.trans s.symm) xy
      | exact Or.inl ⟨r, Or.inl s⟩
      | exact Or.inl ⟨r, Or.inr s⟩
      | exact Or.inr (Or.inl ⟨r, Or.inl s⟩)
      | exact Or.inr (Or.inl ⟨r, Or.inr s⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨r, s⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, s⟩))
  have p1 := bad i u (by simp [hi, hu, iu]) bu
  have p2 := bad i w (by simp [hi, hw, iw]) bw
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 nt ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hj, false_or] at m
  rcases p1 with ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ <;>
    rcases p2 with ⟨r', s'⟩ | ⟨r', s'⟩ | ⟨r', s'⟩ | ⟨r', s'⟩
  -- `i` is the same in both, and `u ≠ w`
  all_goals first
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
    | exact absurd (s.trans s'.symm) uw
    | skip
  · left
    refine ⟨r, ?_⟩
    rcases m with q | q | q | q
    · exact absurd (r.trans q.symm) ij
    · rcases s with s | s
      · exact absurd (s.trans q.symm) uj
      · rcases s' with s' | s'
        · exact absurd (s'.trans q.symm) wj
        · exact absurd (s.trans s'.symm) uw
    · rcases s with s | s
      · rcases s' with s' | s'
        · exact absurd (s.trans s'.symm) uw
        · exact absurd (s'.trans q.symm) wj
      · exact absurd (s.trans q.symm) uj
    · exact q
  · right
    refine ⟨r, ?_⟩
    rcases m with q | q | q | q
    · rcases s with s | s
      · exact absurd (s.trans q.symm) uj
      · rcases s' with s' | s'
        · exact absurd (s'.trans q.symm) wj
        · exact absurd (s.trans s'.symm) uw
    · exact absurd (r.trans q.symm) ij
    · exact q
    · rcases s with s | s
      · rcases s' with s' | s'
        · exact absurd (s.trans s'.symm) uw
        · exact absurd (s'.trans q.symm) wj
      · exact absurd (s.trans q.symm) uj


/-- [J.4]: the two couple thresholds. -/
theorem j4 (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) :
    2 * Ex v h {h, a, c} + 3 * Ex v h {h, b, d} ≤
      3 * Ex v h {h, a, b} + (v {h, a} + v {h, d} - v {a, d} - 2 * lv v h) ∧
    3 * Ex v h {h, a, c} + 2 * Ex v h {h, b, d} ≤
      3 * Ex v h {h, a, b} + (v {h, b} + v {h, c} - v {b, c} - 2 * lv v h) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
  have n4 : [h, a, c].Nodup := by simp [ha, hc, ac]
  have n5 : [h, b, d].Nodup := by simp [hb, hd, bd]
  have t1 := t_bounds H n3
  have t2 := t_bounds H n4
  have t3 := t_bounds H n5
  have two : ∀ i j : Fin 5, i ≠ j → 7/25 ≤ v {i, j} ∧ v {i, j} ≤ 7/20 :=
    fun i j h => H.two _ (Finset.card_pair h)
  have w1 := two h a ha
  have w2 := two h b hb
  have w3 := two h c hc
  have w4 := two h d hd
  have x1 := two a d ad
  have x2 := two b c bc
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebd := F.Ebd
  have e1 := T.le1
  have e2 := T.le2
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

theorem cutG (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) {x : Fin 5 → ℝ}
    (_ : x ∈ Upp v h a b c d) (ca : CutP v h a d → v {a, d} ≤ x a + x d)
    (cb : CutP v h b c → v {b, c} ≤ x b + x c) : x ∈ Cut v h := by
  intro i j C
  rcases cut_p T C with ⟨r, s⟩ | ⟨r, s⟩ <;> rw [r, s] at C ⊢
  exacts [ca C, cb C]

/-- [J.3] for the couple `(hab, hac)`: on `U` or `G1`. -/
theorem tbPa (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) {x : Fin 5 → ℝ}
    (t : TB v h a b c d x) : x ∈ Upp v h a b c d ∩ Cut v h := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  obtain ⟨-, jb⟩ := ljG H T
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
  have mU : x ∈ Upp v h a b c d := by
    refine ⟨t.imp, k, al, be, be - (Ex v h {h, a, b} - Ex v h {h, a, c}), 0,
      ⟨kk, al0', be0, rc0, le_rfl, by linarith, ?_⟩, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
    rcases le_or_gt (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) k with s | s
    · refine Or.inl ⟨s, by linarith, by linarith, (max_eq_right rc0).symm,
        (max_eq_left (by linarith)).symm⟩
    · exact Or.inr ⟨s.le, Or.inl ⟨rfl, rfl, by linarith⟩⟩
  exact ⟨mU, cutG H T mU (fun _ => qw) (fun _ => by linarith)⟩

/-- [J.3] for the couple `(hab, hbd)`: on `U`, or on `G2` when `be <= B - sigma + k`. -/
theorem tbPb (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) {x : Fin 5 → ℝ}
    (t : TB v h b a d c x)
    (on : Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ x h - lv v h ∨
      x b + x h - v {h, b} ≤ Ex v h {h, a, b} - Ex v h {h, a, c} -
        (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (x h - lv v h)) :
    x ∈ Upp v h a b c d ∩ Cut v h := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  obtain ⟨ja, -⟩ := ljG H T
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
  have mU : x ∈ Upp v h a b c d := by
    refine ⟨t.imp, k, al, be, 0, al - (Ex v h {h, a, b} - Ex v h {h, b, d}),
      ⟨kk, al0', be0, le_rfl, rd0, by linarith, ?_⟩, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
    rcases le_or_gt (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) k with s | s
    · refine Or.inl ⟨s, by linarith, by linarith, (max_eq_left (by linarith)).symm,
        (max_eq_right rd0).symm⟩
    · have w : be ≤ Ex v h {h, a, b} - Ex v h {h, a, c} -
          (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + k := by
        rcases on with o | o <;> linarith
      exact Or.inr ⟨s.le, Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩)⟩
  exact ⟨mU, cutG H T mU (fun _ => by linarith) (fun _ => qw)⟩

theorem lowerGL (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ (Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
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
    fun x q r => nd ⟨x, Or.inl q, r⟩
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

/-- **A cut P player with `sigma > 0`.**  At the two fifth players the threshold may be lowered to
`l_h + sigma`.  Demands on the partners `a` and `b`, in point form. -/
theorem pg_cut (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d)
    (K : Set (Fin 5 → ℝ)) (s1 : Upp v h a b c d ∩ Cut v h ⊆ K) (s2 : Low v h a b c d ⊆ K)
    (paa : CutP v h a d → PaP v h a b c d K) (pab : CutP v h b c → PaP v h b a d c K)
    (sra : CutP v h a d → SrvP v h a b c d K) (srb : CutP v h b c → SrvP v h b a d c K) :
    PropsT v h K (fun j t => Thr v h j t ∨ ((j = c ∨ j = d) ∧
      lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) ≤ t)) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  obtain ⟨ja, jb⟩ := ljG H T
  obtain ⟨J4a, J4b⟩ := j4 H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
  have h1 : Arm v h (lv v h) := arm_of_four n (arm_of_bad H nab T.bab) (arm_of_bad' H nab T.bab)
    (arm_of_bad' H nac T.bac) (arm_of_bad' H nbd T.bbd)
  have hba : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  have La : Lc v h a b c d = lv v h + Ex v h {h, a, c} := by
    have f3 := F.f3
    have dD := F.dD
    have Eac := F.Eac
    have Eab := F.Eab
    unfold Lc; linarith
  have Lb : Lc v h b a d c = lv v h + Ex v h {h, b, d} := by
    have f3 := F.f3
    have dD := F.dD
    have Ebd := F.Ebd
    have Eab := F.Eab
    unfold Lc; rw [hba]; linarith
  have Ja : CutP v h a d →
      0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 := by
    intro C
    obtain ⟨u, w, m, bu, bw, J⟩ := C
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨-, hu, hw, -⟩, ⟨au, aw, -⟩, ⟨uw, -⟩, -⟩ := m0
    have only : ∀ x : Fin 5, h ≠ x → a ≠ x → 0 < Ex v h {h, a, x} → x = b ∨ x = c := by
      intro x hx ax q
      have xm : x ∈ ({h, a, x} : Finset (Fin 5)) := by simp
      rcases T.only _ (tri_mem h a x (by simp [ha, hx, ax])) q with o | o | o <;> rw [o] at xm <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hx, Ne.symm ax, false_or] at xm
      · exact Or.inl xm
      · exact Or.inr xm
      · rcases xm with r | r
        · exact Or.inl r
        · have am : a ∈ ({h, a, x} : Finset (Fin 5)) := by simp
          rw [o] at am
          simp [Ne.symm ha, ab, ad] at am
    rcases only u hu au bu with r | r <;> rcases only w hw aw bw with s | s <;>
      rw [r, s] at J uw
    · exact absurd rfl uw
    · exact J
    · linarith
    · exact absurd rfl uw
  have Jb : CutP v h b c →
      0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2 := by
    intro C
    obtain ⟨u, w, m, bu, bw, J⟩ := C
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨-, hu, hw, -⟩, ⟨bu', bw', -⟩, ⟨uw, -⟩, -⟩ := m0
    have only : ∀ x : Fin 5, h ≠ x → b ≠ x → 0 < Ex v h {h, b, x} → x = a ∨ x = d := by
      intro x hx bx q
      have xm : x ∈ ({h, b, x} : Finset (Fin 5)) := by simp
      rcases T.only _ (tri_mem h b x (by simp [hb, hx, bx])) q with o | o | o <;> rw [o] at xm <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hx, Ne.symm bx, false_or,
          or_false] at xm
      · exact Or.inl xm
      · rcases xm with r | r
        · exact Or.inl r
        · have bm : b ∈ ({h, b, x} : Finset (Fin 5)) := by simp
          rw [o] at bm
          simp [Ne.symm hb, Ne.symm ab, bc] at bm
      · exact Or.inr xm
    rcases only u hu bu' bu with r | r <;> rcases only w hw bw' bw with s | s <;>
      rw [r, s] at J uw
    · exact absurd rfl uw
    · exact J
    · linarith
    · exact absurd rfl uw
  have na : [h, a, b, c, d].Nodup := n
  have nb : [h, b, a, d, c].Nodup := by
    simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
  have rcd : Ex v h {h, c, d} ≤ 0 := by
    by_contra q
    have q := not_le.1 q
    have m : ({h, c, d} : Finset (Fin 5)) ∈ tri h := tri_mem h c d (by simp [hc, hd, cd])
    have mc : c ∈ ({h, c, d} : Finset (Fin 5)) := by simp
    have md : d ∈ ({h, c, d} : Finset (Fin 5)) := by simp
    rcases T.only _ m q with r | r | r <;> rw [r] at mc md
    · simp [Ne.symm hc, Ne.symm ac, Ne.symm bc] at mc
    · simp [Ne.symm hd, Ne.symm ad, Ne.symm cd] at md
    · simp [Ne.symm hc, Ne.symm bc, cd] at mc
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
  rw [← hr] at rcd
  rw [← hD, ← he, ← he'] at J4a J4b
  rw [← he] at La
  rw [← he'] at Lb
  rw [← hD, ← he, ← he']
  obtain ⟨ka, hka⟩ : ∃ w, w = v {h, a} + v {h, d} - v {a, d} - 2 * lv v h := ⟨_, rfl⟩
  obtain ⟨kb, hkb⟩ : ∃ w, w = v {h, b} + v {h, c} - v {b, c} - 2 * lv v h := ⟨_, rfl⟩
  rw [← hka] at J4a
  rw [← hkb] at J4b
  have ka0 : 0 ≤ ka := by linarith
  have kb0 : 0 ≤ kb := by linarith
  have mk : ∀ k al be ga de : ℝ, InUp D e e' r k al be ga de →
      ∃ x ∈ Upp v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
        x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
        x d = v {h, d} - (lv v h + k) + de := by
    intro k al be ga de I
    rw [hD, he, he', hr] at I
    exact mkUp H T k al be ga de I
  refine ⟨fun z hz zK _ nl => ?_, fun j jh z hz zK _ zj lz lj nt => ?_, ?_, ?_⟩
  · obtain ⟨x, hx, dm⟩ := lowerGL H T z hz (fun a' => zK (s2 a')) nl
    exact ⟨x, hx.elim (fun m => Or.inl (s2 m)) Or.inr, dm⟩
  · -- (B1)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have nt1 : ¬ Thr v h j (z h) := fun a' => nt (Or.inl a')
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have jm : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    have sub : (∃ x ∈ K, VNM.Dominates v x z) → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z :=
      fun ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
    have dom : ∀ (x : Fin 5 → ℝ) (k : ℝ), x ∈ Upp v h a b c d → x ∈ Cut v h →
        x h = lv v h + k → x j = v {h, j} - (lv v h + k) → h ≠ j → z h - lv v h < k →
        k < v {h, j} - z j - lv v h → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro x k mx cx xh xj hj k1 k2
      exact sub ⟨x, s1 ⟨mx, cx⟩, dom_pair hj (by rw [xh, xj]; linarith)
        (by rw [xh]; linarith) (by rw [xj]; linarith)⟩
    have pick : ∀ cap : ℝ, z h - lv v h < cap →
        ∃ k, 0 ≤ k ∧ k < cap ∧ z h - lv v h < k ∧ k < v {h, j} - z j - lv v h := by
      intro cap cl
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min cl (show z h - lv v h < v {h, j} - z j - lv v h by linarith))
      exact ⟨k, by linarith, k2.trans_le (min_le_left _ _), k1, k2.trans_le (min_le_right _ _)⟩
    have thr' : (j = a ∨ j = d → lv v h + e ≤ z h) → (j = b ∨ j = c → lv v h + e' ≤ z h) →
        False := fun q1 q2 => by
      rw [he] at q1; rw [he'] at q2
      exact nt1 (thr H T h1 (z h) j lz q1 q2 jm)
    rcases jm with rj | rj | rj | rj
    · have low : z h < lv v h + e := by
        refine not_le.1 fun q => thr' (fun _ => q) (fun q' => ?_)
        rcases q' with q' | q'
        · exact absurd (rj.symm.trans q') ab
        · exact absurd (rj.symm.trans q') ac
      by_cases C : CutP v h a d
      · rw [rj] at zj lj
        refine sub (pair_pts H na (Ja C) z L (lv_le _ _ lj) (by rw [La]; exact low) zj K
          (fun y ly yL yw _ => ?_) (paa C))
        obtain ⟨x, t, e1', e2'⟩ := tb_pt H na y ly yL yw
        exact ⟨x, s1 (tbPa H T t), e1', e2'⟩
      obtain ⟨k, k0, kc, k1, k2⟩ := pick e (by linarith)
      obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * k + (D - e)) / 2 := ⟨_, rfl⟩
      have I : InUp D e e' r k 0 be (be - (D - e)) 0 := by
        refine ⟨k0, le_rfl, by linarith, by linarith, le_rfl, by linarith, ?_⟩
        rcases le_or_gt (e + e' - D) k with s | s
        · refine Or.inl ⟨s, kc.le, by linarith, (max_eq_right (by linarith)).symm,
            (max_eq_left (by linarith)).symm⟩
        · exact Or.inr ⟨s.le, Or.inl ⟨rfl, rfl, by linarith⟩⟩
      obtain ⟨x, mx, xh, xa, xb, xc, -⟩ := mk _ _ _ _ _ I
      have cx : x ∈ Cut v h := cutG H T mx (fun c' => (C c').elim)
        (fun _ => by rw [xb, xc]; linarith)
      rw [← rj] at xa
      exact dom x k mx cx xh (by rw [xa]; ring) (rj ▸ ha) k1 k2
    · have low : z h < lv v h + e' := by
        refine not_le.1 fun q => thr' (fun q' => ?_) (fun _ => q)
        rcases q' with q' | q'
        · exact absurd (q'.symm.trans rj) ab
        · exact absurd (rj.symm.trans q') bd
      by_cases C : CutP v h b c
      · rw [rj] at zj lj
        refine sub (pair_pts H nb (Jb C) z L (lv_le _ _ lj) (by rw [Lb]; exact low) zj K
          (fun y ly yL yw _ => ?_) (pab C))
        by_cases s : y - lv v h < e + e' - D - (D - e)
        · have I : InUp D e e' r (y - lv v h) (e + (y - lv v h)) 0 0
              (D - e + 2 * (y - lv v h)) :=
            ⟨by linarith, by linarith, le_rfl, le_rfl, by linarith, by ring,
              Or.inr ⟨by linarith, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, by linarith,
                by linarith⟩))⟩⟩
          obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk _ _ _ _ _ I
          have cx : x ∈ Cut v h := cutG H T mx (fun _ => by rw [xa, xd]; linarith)
            (fun _ => by rw [xb, xc]; linarith)
          exact ⟨x, s1 ⟨mx, cx⟩, by rw [xh]; ring, by rw [xb]; ring⟩
        · obtain ⟨x, t, e1', e2'⟩ := tb_pt H nb y ly yL yw
          refine ⟨x, s1 (tbPb H T t (Or.inr ?_)), e1', e2'⟩
          rw [← hD, ← he, ← he', e1', e2']; linarith
      obtain ⟨k, k0, kc, k1, k2⟩ := pick e' (by linarith)
      have point : ∃ al ga de : ℝ, InUp D e e' r k al 0 ga de ∧ 2 * k - ka ≤ al + de := by
        rcases le_or_gt (e + e' - D) k with s | s
        · refine ⟨(D + 3 * k + (D - e')) / 2, 0, (D + 3 * k + (D - e')) / 2 - (D - e'),
            ⟨k0, by linarith, le_rfl, le_rfl, by linarith, by linarith, Or.inl ⟨s, by linarith,
              by linarith, (max_eq_left (by linarith)).symm, (max_eq_right (by linarith)).symm⟩⟩,
            by linarith⟩
        rcases le_or_gt (2 * (e + e' - D) - e') k with t | t
        · exact ⟨(D + 3 * k + (D - e')) / 2, 0, (D + 3 * k + (D - e')) / 2 - (D - e'),
            ⟨k0, by linarith, le_rfl, le_rfl, by linarith, by linarith, Or.inr ⟨s.le,
              Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩)⟩⟩, by linarith⟩
        · exact ⟨e + k, 0, D - e + 2 * k, ⟨k0, by linarith, le_rfl, le_rfl, by linarith,
            by linarith, Or.inr ⟨s.le, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, by linarith,
              by linarith⟩))⟩⟩, by linarith⟩
      obtain ⟨al, ga, de, I, cA⟩ := point
      obtain ⟨x, mx, xh, xa, xb, -, xd⟩ := mk _ _ _ _ _ I
      have cx : x ∈ Cut v h := cutG H T mx (fun _ => by rw [xa, xd]; linarith)
        (fun c' => (C c').elim)
      rw [← rj] at xb
      exact dom x k mx cx xh (by rw [xb]; ring) (rj ▸ hb) k1 k2
    · have low : z h < lv v h + (e + e' - D) :=
        not_le.1 fun q => nt (Or.inr ⟨Or.inl rj, q⟩)
      obtain ⟨k, k0, kc, k1, k2⟩ := pick (e + e' - D) (by linarith)
      have I : InUp D e e' r k (e + k) (D - e) 0 (2 * k) :=
        ⟨k0, by linarith, by linarith, le_rfl, by linarith, by ring,
          Or.inr ⟨kc.le, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, by linarith, le_rfl⟩))⟩⟩
      obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk _ _ _ _ _ I
      have cx : x ∈ Cut v h := cutG H T mx (fun _ => by rw [xa, xd]; linarith)
        (fun _ => by rw [xb, xc]; linarith)
      rw [← rj] at xc
      exact dom x k mx cx xh (by rw [xc]; ring) (rj ▸ hc) k1 k2
    · have low : z h < lv v h + (e + e' - D) :=
        not_le.1 fun q => nt (Or.inr ⟨Or.inr rj, q⟩)
      obtain ⟨k, k0, kc, k1, k2⟩ := pick (e + e' - D) (by linarith)
      have I : InUp D e e' r k (e - k) (D - e + 2 * k) (2 * k) 0 := by
        refine ⟨k0, by linarith, by linarith, by linarith, le_rfl, by ring, ?_⟩
        exact Or.inr ⟨kc.le, Or.inl ⟨rfl, by ring, by linarith⟩⟩
      obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk _ _ _ _ _ I
      have cx : x ∈ Cut v h := cutG H T mx (fun _ => by rw [xa, xd]; linarith)
        (fun _ => by rw [xb, xc]; linarith)
      rw [← rj] at xd
      exact dom x k mx cx xh (by rw [xd]; ring) (rj ▸ hd) k1 k2
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
    have L := lv_le h _ (lz h)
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
    have sub : (∃ x ∈ K, VNM.Dominates v x z) → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z :=
      fun ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
    by_cases A1 : CutP v h a d ∧ k0 + sa < e
    · obtain ⟨C, u⟩ := A1
      refine sub ?_
      have U0 : 0 < Lc v h a b c d - z h - (z h + z a - v {h, a}) := by rw [La]; linarith
      by_cases side : v {a, d} - z a ≤ v {h, d} - z h
      · exact joint_case_ge H na z hz P2 L U0 side K (fun x t _ => s1 (tbPa H T t)) zK
      refine sra C z hz P2 (lv_le _ _ (lz a)) ?_ (not_le.1 side) zK
      have La' : Lc v a h b c d = Lc v h a b c d - v {h, d} + v {a, d} := by
        have c1 : ∀ x : Fin 5, ({a, h, x} : Finset (Fin 5)) = {h, a, x} := fun x =>
          Finset.insert_comm a h {x}
        unfold Lc; rw [c1, c1, Finset.pair_comm a h]; ring
      rw [La', Finset.pair_comm a h]; linarith [not_le.1 side]
    by_cases B1 : CutP v h b c ∧ k0 + sb < e' ∧
        (e + e' - D ≤ k0 ∨ sb < D - e - (e + e' - D) + k0)
    · obtain ⟨C, u, w⟩ := B1
      refine sub ?_
      have U0 : 0 < Lc v h b a d c - z h - (z h + z b - v {h, b}) := by rw [Lb]; linarith
      by_cases side : v {b, c} - z b ≤ v {h, c} - z h
      · obtain ⟨del, del0, dp⟩ : ∃ del : ℝ, 0 < del ∧ ∀ t, 0 ≤ t → t ≤ del →
            e + e' - D ≤ k0 + t ∨ sb + 2 * t ≤ D - e - (e + e' - D) + (k0 + t) := by
          by_cases s : e + e' - D ≤ k0
          · exact ⟨1, one_pos, fun t t0 _ => Or.inl (by linarith)⟩
          have w' := w.resolve_left s
          exact ⟨D - e - (e + e' - D) + k0 - sb, by linarith, fun t _ t1 => Or.inr (by linarith)⟩
        refine joint_case_del H nb z hz P2 L U0 side K del del0 (fun x t x1 x2 x3 => ?_) zK
        refine s1 (tbPb H T t ?_)
        rcases dp (x h - z h) (by linarith) x3 with q | q
        · exact Or.inl (by rw [← hD, ← he, ← he']; linarith)
        · exact Or.inr (by rw [← hD, ← he, ← he']; linarith)
      refine srb C z hz P2 (lv_le _ _ (lz b)) ?_ (not_le.1 side) zK
      have Lb' : Lc v b h a d c = Lc v h b a d c - v {h, c} + v {b, c} := by
        have c1 : ∀ x : Fin 5, ({b, h, x} : Finset (Fin 5)) = {h, b, x} := fun x =>
          Finset.insert_comm b h {x}
        unfold Lc; rw [c1, c1, Finset.pair_comm b h]; ring
      rw [Lb', Finset.pair_comm b h]; linarith [not_le.1 side]
    have ca : CutP v h a d → e ≤ k0 + sa := fun C => not_lt.1 fun q => A1 ⟨C, q⟩
    have cb : CutP v h b c → e' ≤ k0 + sb ∨
        (k0 < e + e' - D ∧ D - e - (e + e' - D) + k0 ≤ sb) := fun C => by
      by_cases u : k0 + sb < e'
      · exact Or.inr ⟨not_le.1 fun q => B1 ⟨C, u, Or.inl q⟩, not_lt.1 fun q => B1 ⟨C, u, Or.inr q⟩⟩
      · exact Or.inl (not_lt.1 u)
    -- `z` itself is a point of an upper piece
    have onz : InUp D e e' r k0 sa sb sc sd → False := by
      intro I
      apply zK
      rw [hD, he, he', hr] at I
      exact s1 ⟨⟨hz, k0, sa, sb, sc, sd, I, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩, fun i j C => P2 i j C.ne.2.2⟩
    -- a point of the upper pieces with excesses above `sig`
    have finish : ∀ eta al be ga de : ℝ, 0 < eta → InUp D e e' r (k0 + eta) al be ga de →
        (CutP v h a d → 2 * (k0 + eta) - ka ≤ al + de) →
        (CutP v h b c → 2 * (k0 + eta) - kb ≤ be + ga) →
        (sa + eta < al ∧ sb + eta < be ∧ al + be ≤ D + (k0 + eta)) ∨
        (sa + eta < al ∧ sc + eta < ga ∧ al + ga ≤ e + (k0 + eta)) ∨
        (sb + eta < be ∧ sd + eta < de ∧ be + de ≤ e' + (k0 + eta)) ∨
        (sc + eta < ga ∧ sd + eta < de ∧ ga + de ≤ (k0 + eta) + r) →
        ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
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
      have xk : x ∈ K := s1 ⟨mx, cutG H T mx
        (fun C => by rw [xa, xd]; linarith [cA C])
        (fun C => by rw [xb, xc]; linarith [cB C])⟩
      refine ⟨x, Or.inl xk, ?_⟩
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
          al + be + ga + de = D + 3 * k → InUp D e e' r k al be ga de :=
        fun k al be ga de s ke al0 be0 top eg ed t =>
          ⟨by linarith, al0, be0, eg ▸ le_max_left _ _, ed ▸ le_max_left _ _, t,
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
            ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
          intro eta eta0 sm way
          obtain ⟨al, hal⟩ : ∃ w, w = sa + 2 * eta := ⟨_, rfl⟩
          obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e) - al) / 2 := ⟨_, rfl⟩
          rw [← hal, ← hbe] at way
          have I := upU (k0 + eta) al be (be - (D - e)) 0 (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (max_eq_right (by linarith)).symm
            (max_eq_left (by linarith)).symm (by linarith)
          refine finish eta _ _ _ _ eta0 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) ?_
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
            ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
          intro eta eta0 sm way
          obtain ⟨be, hbe⟩ : ∃ w, w = sb + 2 * eta := ⟨_, rfl⟩
          obtain ⟨al, hal⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e') - be) / 2 := ⟨_, rfl⟩
          rw [← hbe, ← hal] at way
          have I := upU (k0 + eta) al be 0 (al - (D - e')) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (max_eq_left (by linarith)).symm
            (max_eq_right (by linarith)).symm (by linarith)
          refine finish eta _ _ _ _ eta0 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) ?_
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
      exact absurd (safe H T h1 z (lz h) S Sc hS (by rw [← hD, ← he, ← he', ← hk0]; linarith) P2
        (by rw [← he, ← hk0, ← hsa]; linarith) (by rw [← he', ← hk0, ← hsb]; linarith)) ns
    -- `k0 < sigma`: the faces
    have low : ∀ k al be ga de : ℝ, 0 ≤ k → k ≤ e + e' - D → 0 ≤ al → 0 ≤ be → 0 ≤ ga →
        0 ≤ de → al + be + ga + de = D + 3 * k →
        ((de = 0 ∧ ga = be - (D - e) ∧ al + be ≤ D + k) ∨
          (ga = 0 ∧ de = al - (D - e') ∧ e + k ≤ al) ∨
          (al + ga = e + k ∧ be + de = D - e + 2 * k ∧ D + k ≤ al + be ∧ k + r ≤ ga + de) ∨
          (al = e + k ∧ ga = 0 ∧ be + de = D - e + 2 * k ∧ D - e - (e + e' - D) + k ≤ be ∧
            be ≤ D - e)) → InUp D e e' r k al be ga de :=
      fun k al be ga de k0' ks al0 be0 ga0 de0 t way =>
        ⟨k0', al0, be0, ga0, de0, t, Or.inr ⟨ks, way⟩⟩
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
          ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
        intro eta eta0 sm sm2 way
        obtain ⟨al, hal⟩ : ∃ w, w = sa + 2 * eta := ⟨_, rfl⟩
        obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e) - al) / 2 := ⟨_, rfl⟩
        rw [← hal, ← hbe] at way
        have I := low (k0 + eta) al be (be - (D - e)) 0 (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
          (Or.inl ⟨rfl, rfl, by linarith⟩)
        refine finish eta _ _ _ _ eta0 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) ?_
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
        ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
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
          ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
        intro eta eta0 sm sm2 way
        have I := low (k0 + eta) (al0 + eta / 2) (sb + 2 * eta) 0 (al0 + eta / 2 - (D - e'))
          (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
          (by linarith) (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩))
        refine finish eta _ _ _ _ eta0 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) ?_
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
        InUp D e e' r k (e + k - q) (D - e + q) q (2 * k - q) := fun k q k0' ks q0 qk =>
      low _ _ _ _ _ k0' ks (by linarith) (by linarith) q0 (by linarith) (by ring)
        (Or.inr (Or.inr (Or.inl ⟨by ring, by ring, by linarith, by linarith⟩)))
    rcases lt_trichotomy (e + k0 - sa - sc) 0 with DS | DS | DS
    · -- `D_S < 0`
      rcases le_or_gt (D - e) sb with b1 | b1
      · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (D - e + 2 * k0 - sb - sd) 1
          (by linarith) (by linarith) one_pos
        have I := Fpt (k0 + eta) (sb + 2 * eta - (D - e)) (by linarith) (by linarith)
          (by linarith) (by linarith)
        refine finish eta _ _ _ _ x1 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) (Or.inr (Or.inr (Or.inl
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
      exact finish eta _ _ _ _ x1 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) (Or.inr (Or.inr (Or.inl
        ⟨by linarith, l4, by linarith⟩)))
    · -- `D_S = 0`
      rcases lt_or_ge sb (D - e - (e + e' - D) + k0) with b1 | b1
      · exact g2 b1
      rcases lt_trichotomy (D + k0 - sa - sb) 0 with DT | DT | DT
      · rcases le_or_gt (k0 + r) (sc + sd) with c1 | c1
        · exact (onz (low _ _ _ _ _ k00 small.le sa0 sb0 sc0 sd0 total
            (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, c1⟩))))).elim
        obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (k0 + r - sc - sd) (e - k0)
          (by linarith) (by linarith) (by linarith)
        have I := low (k0 + eta) (e + (k0 + eta) - (sc + 2 * eta))
          (D - e + 2 * (k0 + eta) - (k0 + eta + r - (sc + 2 * eta))) (sc + 2 * eta)
          (k0 + eta + r - (sc + 2 * eta)) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by ring)
          (Or.inr (Or.inr (Or.inl ⟨by ring, by ring, by linarith, by linarith⟩)))
        exact finish eta _ _ _ _ x1 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) (Or.inr (Or.inr (Or.inr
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
      exact finish eta _ _ _ _ x1 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · -- `D_S > 0`
      obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (e + k0 - sa - sc) 1
        (by linarith) DS one_pos
      have I := Fpt (k0 + eta) (e + (k0 + eta) - (sa + 2 * eta)) (by linarith) (by linarith)
        (by linarith) (by linarith)
      exact finish eta _ _ _ _ x1 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ q
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

/-- The pairs with the two fifth players are served by the core at every level above `l_h`. -/
theorem pg_pd (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d)
    (z : Fin 5 → ℝ) (lz : Lev v h (z h))
    (big : lv v h + (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) ≤ z h) (w : Fin 5) (hw : w = c ∨ w = d) (hd : Thr v w h (z w))
    (hlt : z h + z w < v {h, w}) (hP : Pn v h w ≤ v {h, w}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd'⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have sg := T.sig
  have L := lv_le h _ lz
  have h1 : Arm v h (lv v h) := arm_of_four n
    (arm_of_bad H (show [h, a, b].Nodup by simp [ha, hb, ab]) T.bab)
    (arm_of_bad' H (show [h, a, b].Nodup by simp [ha, hb, ab]) T.bab)
    (arm_of_bad' H (show [h, a, c].Nodup by simp [ha, hc, ac]) T.bac)
    (arm_of_bad' H (show [h, b, d].Nodup by simp [hb, hd', bd]) T.bbd)
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  have f := three_f (v := v) n
  have d0 : fv v h ≤ lv v h := le_max_left _ _
  have dD := F.dD
  have x1 := X_triple (v := v) h a b (show [h, a, b].Nodup by simp [ha, hb, ab])
  have x2 := X_triple (v := v) h a c (show [h, a, c].Nodup by simp [ha, hc, ac])
  have x3 := X_triple (v := v) h b d (show [h, b, d].Nodup by simp [hb, hd', bd])
  have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
  -- the only unsafe couple that could meet `w` is `(hac, hbd)`, and `sigma <= 0`
  have safecd : X v h {h, a, c} + X v h {h, b, d} + 3 * fv v h ≤ z h := by
    unfold Ex at dD big
    linarith
  have good : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ≠ {h, a, b} →
      ({h, x, y} : Finset (Fin 5)) ≠ {h, a, c} → ({h, x, y} : Finset (Fin 5)) ≠ {h, b, d} →
      Ex v h {h, x, y} ≤ 0 := by
    intro x y m n1 n2 n3
    refine not_lt.1 fun q => ?_
    rcases T.only _ (tri_mem h x y m) q with r | r | r
    exacts [n1 r, n2 r, n3 r]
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
    have nc : ∀ W : Finset (Fin 5), w ∈ W → (W = {h, a, b} → False) ∧
        (w = c → W = {h, b, d} → False) ∧ (w = d → W = {h, a, c} → False) := by
      intro W wW
      refine ⟨fun e => ?_, fun r e => ?_, fun r e => ?_⟩
      · rw [e] at wW
        rcases hw with r | r <;> rw [r] at wW <;>
          simp [Ne.symm hc, Ne.symm hd', Ne.symm ac, Ne.symm bc, Ne.symm ad, Ne.symm bd] at wW
      · rw [e, r] at wW
        simp [Ne.symm hc, Ne.symm bc, cd] at wW
      · rw [e, r] at wW
        simp [Ne.symm hd', Ne.symm ad, Ne.symm cd] at wW
    -- the couple is `(hac, hbd)`
    have two : (U = {h, a, c} ∧ U' = {h, b, d}) ∨ (U = {h, b, d} ∧ U' = {h, a, c}) := by
      have dis : ∀ x : Fin 5, x ≠ h → x ∈ U → x ∈ U' → ¬ Disjoint (U.erase h) (U'.erase h) :=
        fun x xh x1' x2' dj => Finset.disjoint_left.1 dj (Finset.mem_erase.2 ⟨xh, x1'⟩)
          (Finset.mem_erase.2 ⟨xh, x2'⟩)
      obtain ⟨ne, cc⟩ := cp
      have both : w ∈ U → w ∈ U' → False := by
        intro q q'
        rcases T.only U (mem U cU mU) bU with r | r | r <;>
          rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r'
        all_goals first
          | exact ne (r.trans r'.symm)
          | exact (nc U q).1 r
          | exact (nc U' q').1 r'
          | (rcases hw with s | s
             · first
               | exact (nc U q).2.1 s r
               | exact (nc U' q').2.1 s r'
             · first
               | exact (nc U q).2.2 s r
               | exact (nc U' q').2.2 s r')
      have dj : Disjoint (U.erase h) (U'.erase h) := by
        rcases cc with c' | ⟨m1, m2⟩ | ⟨m1, m2⟩
        · exact c'
        · exact (both m1 m2).elim
        · rcases side with q | q
          exacts [(m1 q).elim, (m2 q).elim]
      have am : a ∈ ({h, a, b} : Finset (Fin 5)) ∧ a ∈ ({h, a, c} : Finset (Fin 5)) := by simp
      have bm : b ∈ ({h, a, b} : Finset (Fin 5)) ∧ b ∈ ({h, b, d} : Finset (Fin 5)) := by simp
      rcases T.only U (mem U cU mU) bU with r | r | r <;>
        rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r'
      · exact absurd (r.trans r'.symm) ne
      · exact absurd dj (dis a (Ne.symm ha) (r ▸ am.1) (r' ▸ am.2))
      · exact absurd dj (dis b (Ne.symm hb) (r ▸ bm.1) (r' ▸ bm.2))
      · exact absurd dj (dis a (Ne.symm ha) (r ▸ am.2) (r' ▸ am.1))
      · exact absurd (r.trans r'.symm) ne
      · exact Or.inl ⟨r, r'⟩
      · exact absurd dj (dis b (Ne.symm hb) (r ▸ bm.2) (r' ▸ bm.1))
      · exact Or.inr ⟨r, r'⟩
      · exact absurd (r.trans r'.symm) ne
    rcases two with ⟨r, r'⟩ | ⟨r, r'⟩ <;> rw [r, r']
    · exact safecd
    · rw [add_comm (X v h {h, b, d})]; exact safecd
  rcases hw with r | r
  · -- the fifth player of the couple at `b`
    have nod : [h, c, a, b, d].Nodup := by
      simp [hc, ha, hb, hd', Ne.symm ac, Ne.symm bc, cd, ab, ad, bd]
    have g : Ex v h {h, a, d} ≤ 0 := good a d (by simp [ha, hd', ad])
      (fun e => by
        have : d ∈ ({h, a, b} : Finset (Fin 5)) := by rw [← e]; simp
        simp [Ne.symm hd', Ne.symm ad, Ne.symm bd] at this)
      (fun e => by
        have : d ∈ ({h, a, c} : Finset (Fin 5)) := by rw [← e]; simp
        simp [Ne.symm hd', Ne.symm ad, Ne.symm cd] at this)
      (fun e => by
        have : a ∈ ({h, b, d} : Finset (Fin 5)) := by rw [← e]; simp
        simp [Ne.symm ha, ab, ad] at this)
    rw [r] at hd hlt hP cpl
    refine lemmaPj3 H z (p := h) (w := c) (q := a) (b := b) (c := d) nod lz (h1.mono L) cpl ?_ hd
      hlt hP
    have x4 := X_triple (v := v) h a d (show [h, a, d].Nodup by simp [ha, hd', ad])
    have f' : v {h, a} + v {h, b} + v {h, c} + v {h, d} = 3 * fv v h + 1 := by linarith
    unfold Ex at dD e1 e2 g sg
    linarith
  · have nod : [h, d, a, b, c].Nodup := by
      simp [hd', ha, hb, hc, Ne.symm ad, Ne.symm bd, Ne.symm cd, ab, ac, bc]
    have g : Ex v h {h, b, c} ≤ 0 := good b c (by simp [hb, hc, bc])
      (fun e => by
        have : c ∈ ({h, a, b} : Finset (Fin 5)) := by rw [← e]; simp
        simp [Ne.symm hc, Ne.symm ac, Ne.symm bc] at this)
      (fun e => by
        have : b ∈ ({h, a, c} : Finset (Fin 5)) := by rw [← e]; simp
        simp [Ne.symm hb, Ne.symm ab, bc] at this)
      (fun e => by
        have : c ∈ ({h, b, d} : Finset (Fin 5)) := by rw [← e]; simp
        simp [Ne.symm hc, Ne.symm bc, cd] at this)
    rw [r] at hd hlt hP cpl
    refine lemmaPj3 H z (p := h) (w := d) (q := a) (b := b) (c := c) nod lz (h1.mono L) cpl ?_ hd
      hlt hP
    have x4 := X_triple (v := v) h b c (show [h, b, c].Nodup by simp [hb, hc, bc])
    unfold Ex at dD e1 e2 g sg
    linarith

#print axioms pg_cut
#print axioms pg_pd

end PG

end VNM.Tops
