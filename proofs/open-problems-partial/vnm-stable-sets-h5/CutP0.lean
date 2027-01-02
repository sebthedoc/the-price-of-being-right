import CutND
import FourP5

/-!
[J.5] and [J.6] for a P player with `sigma <= 0` under the cuts.
-/

set_option maxHeartbeats 4000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace P3

/-- Lemma J for the two couples: the fifth player's pair holds the level with room. -/
theorem ljP (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) :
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
theorem cut_p {h a b c d : Fin 5} (T : BadP v h a b c d) {i j : Fin 5} (C : CutP v h i j) :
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

theorem cutU (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) {x : Fin 5 → ℝ}
    (_ : x ∈ U v h a b c d) (ca : CutP v h a d → v {a, d} ≤ x a + x d)
    (cb : CutP v h b c → v {b, c} ≤ x b + x c) : x ∈ Cut v h := by
  intro i j C
  rcases cut_p T C with ⟨r, s⟩ | ⟨r, s⟩ <;> rw [r, s] at C ⊢
  exacts [ca C, cb C]

/-- A point of `U` at or below the level satisfies both cuts. -/
theorem ucut0 (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) {x : Fin 5 → ℝ}
    (m : x ∈ U v h a b c d) (low : x h ≤ lv v h) : x ∈ Cut v h := by
  have m' := m
  obtain ⟨-, k, al, be, k0, -, al0, be0, -, -, xh, xa, xb, xc, xd⟩ := m'
  obtain ⟨ja, jb⟩ := ljP H T
  have z1 := le_max_left (0:ℝ) (be - (Ex v h {h, a, b} - Ex v h {h, a, c}))
  have z2 := le_max_left (0:ℝ) (al - (Ex v h {h, a, b} - Ex v h {h, b, d}))
  exact cutU H T m (fun _ => by rw [xa, xd]; linarith) (fun _ => by rw [xb, xc]; linarith)

/-- [J.3] for the couple `(hab, hac)`, `sigma <= 0`. -/
theorem tbPa (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) {x : Fin 5 → ℝ}
    (t : TB v h a b c d x) : x ∈ U v h a b c d ∩ Cut v h := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  obtain ⟨-, jb⟩ := ljP H T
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
  have g1 : max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) =
      be - (Ex v h {h, a, b} - Ex v h {h, a, c}) := max_eq_right rc0
  have g2 : max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) = 0 := max_eq_left (by linarith)
  have be0 : 0 ≤ be := by linarith
  have mU : x ∈ U v h a b c d := by
    refine ⟨t.imp, k, al, be, kk, by linarith, al0', be0, by linarith, by rw [g1, g2]; linarith,
      by linarith, by linarith, by linarith, by rw [g1]; linarith, by rw [g2]; linarith⟩
  exact ⟨mU, cutU H T mU (fun _ => qw) (fun _ => by linarith)⟩

/-- [J.3] for the couple `(hab, hbd)`. -/
theorem tbPb (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) {x : Fin 5 → ℝ}
    (t : TB v h b a d c x) : x ∈ U v h a b c d ∩ Cut v h := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  obtain ⟨ja, -⟩ := ljP H T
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
  have g1 : max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) = 0 := max_eq_left (by linarith)
  have g2 : max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) =
      al - (Ex v h {h, a, b} - Ex v h {h, b, d}) := max_eq_right rd0
  have al0' : 0 ≤ al := by linarith
  have mU : x ∈ U v h a b c d := by
    refine ⟨t.imp, k, al, be, kk, by linarith, al0', be0, by linarith, by rw [g1, g2]; linarith,
      by linarith, by linarith, by linarith, by rw [g1]; linarith, by rw [g2]; linarith⟩
  exact ⟨mU, cutU H T mU (fun _ => by linarith) (fun _ => qw)⟩

theorem lowerC (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ (U v h a b c d ∩ Cut v h) ∪ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ (U v h a b c d ∩ Cut v h) ∪ Low v h a b c d, VNM.Dominates v x z := by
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
  refine Or.inr ⟨hz, m, ta, tb, tc, td, mg, ?_, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩
  have no : ∀ x, x ∈ (U v h a b c d ∩ Cut v h) ∪ Low v h a b c d → VNM.Dominates v x z → False :=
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
      InP (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) k ja jb jc jd →
      ∃ x ∈ (U v h a b c d ∩ Cut v h) ∪ Low v h a b c d, x h = lv v h - k ∧
        x a = v {h, a} - lv v h + ja ∧ x b = v {h, b} - lv v h + jb ∧
        x c = v {h, c} - lv v h + jc ∧ x d = v {h, d} - lv v h + jd := by
    intro k ja jb jc jd km I
    obtain ⟨x, mx, r⟩ := mkL H T k ja jb jc jd (by linarith) I
    exact ⟨x, Or.inr mx, r⟩
  have pairD : ∀ (j : Fin 5) (x : Fin 5 → ℝ) (k y : ℝ), h ≠ j →
      x ∈ (U v h a b c d ∩ Cut v h) ∪ Low v h a b c d → k < m → x h = lv v h - k →
      x j = v {h, j} - lv v h + y → y ≤ k → z j - v {h, j} + lv v h < y → False := by
    intro j x k y hj mx km f1 fj yk yz
    exact no x mx (dom_pair hj (by rw [f1, fj]; linarith) (by rw [f1]; linarith)
      (by rw [fj]; linarith))
  refine core_L P m0 total
    { T := fun k ja jb jc jd I km l1 l2 l3 => ?_, S := fun k ja jb jc jd I km l1 l2 l3 => ?_,
      R := fun k ja jb jc jd I km l1 l2 l3 => ?_, pa := fun k ja jb jc jd I km l1 l2 => ?_,
      pb := fun k ja jb jc jd I km l1 l2 => ?_, pc := fun k ja jb jc jd I km l1 l2 => ?_,
      pd := fun k ja jb jc jd I km l1 l2 => ?_ }
  · have pt' : ∃ x ∈ (U v h a b c d ∩ Cut v h) ∪ Low v h a b c d, x h = lv v h - k ∧
        x a = v {h, a} - lv v h + ja ∧ x b = v {h, b} - lv v h + jb := by
      rcases I with I | ⟨k0, e1, e2, e3, e4, e5⟩
      · obtain ⟨x, mx, f1, f2, f3, -⟩ := src k ja jb jc jd km I
        exact ⟨x, mx, f1, f2, f3⟩
      · have := T.bac
        have := T.bbd
        have := T.sig
        have := T.le1
        obtain ⟨x, mx, f1, f2, f3, -⟩ := mkU H T 0 ja jb 0 0 le_rfl (by linarith) (by linarith)
          (by linarith) (by linarith) (by rw [max_eq_left]; linarith)
          (by rw [max_eq_left]; linarith) (by linarith)
        exact ⟨x, Or.inl ⟨mx, ucut0 H T mx (by rw [f1]; linarith)⟩, by rw [f1, k0]; ring,
          by rw [f2]; ring, by rw [f3]; ring⟩
    obtain ⟨x, mx, f1, f2, f3⟩ := pt'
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

/-- [J.6] for an unsafe couple that is not joint: the points of [22], which lie on the other
cut. -/
theorem unsafe_a (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (K : Set (Fin 5 → ℝ)) (sK : ∀ x, x ∈ U v h a b c d ∩ Cut v h → x ∈ K) (zK : z ∉ K)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (lz : Lev v h (z h))
    (na : ¬ CutP v h a d)
    (uns : z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c}) :
    ∃ x ∈ K, VNM.Dominates v x z := by
  obtain ⟨ja, jb⟩ := ljP H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have sg := T.sig
  obtain ⟨D, hD⟩ : ∃ w, w = Ex v h {h, a, b} := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ w, w = Ex v h {h, a, c} := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ w, w = Ex v h {h, b, d} := ⟨_, rfl⟩
  rw [← hD, ← he] at e1
  rw [← he, ← he'] at e2
  rw [← he'] at e0
  rw [← hD, ← he, ← he'] at sg
  -- a point of `U`
  have mk : ∀ k al be : ℝ, 0 ≤ k → k ≤ e → 0 ≤ al → 0 ≤ be → al + be ≤ D + k →
      al + be + max 0 (be - (D - e)) + max 0 (al - (D - e')) = D + 3 * k →
      ∃ x ∈ U v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
        x b = v {h, b} - (lv v h + k) + be ∧
        x c = v {h, c} - (lv v h + k) + max 0 (be - (D - e)) ∧
        x d = v {h, d} - (lv v h + k) + max 0 (al - (D - e')) := by
    intro k al be k0 ke al0 be0 top tot
    rw [hD] at top tot ⊢
    rw [he] at ke tot ⊢
    rw [he'] at tot ⊢
    exact mkU H T k al be _ _ k0 ke al0 be0 top rfl rfl tot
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
  -- the point of `U` with excesses above `sig`
  have finish : ∀ eta al be ga de : ℝ, 0 < eta → k0 + eta ≤ e → 0 ≤ al → 0 ≤ be →
      al + be ≤ D + (k0 + eta) → ga = max 0 (be - (D - e)) → de = max 0 (al - (D - e')) →
      al + be + ga + de = D + 3 * (k0 + eta) →
      (sa + eta < al ∧ sb + eta < be) ∨ (sa + eta < al ∧ sc + eta < ga ∧
        al + ga ≤ e + (k0 + eta)) ∨ (sb + eta < be ∧ sd + eta < de ∧
        be + de ≤ e' + (k0 + eta)) →
      (CutP v h a d → 2 * (lv v h + (k0 + eta)) - v {h, a} - v {h, d} + v {a, d} ≤ al + de) →
      (CutP v h b c → 2 * (lv v h + (k0 + eta)) - v {h, b} - v {h, c} + v {b, c} ≤ be + ga) →
      ∃ x ∈ K, VNM.Dominates v x z := by
    intro eta al be ga de eta0 ke al0 be0 top eg ed tot way ca cb
    obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk (k0 + eta) al be (by linarith) ke al0 be0 top
      (by rw [← eg, ← ed]; exact tot)
    rw [← eg] at xc
    rw [← ed] at xd
    have gh : z h < x h := by rw [xh]; linarith
    have x_ab : v {h, a, b} = v {h, a} + v {h, b} - lv v h + D := by
      have := F.Eab; rw [← hD] at this; linarith
    have x_ac : v {h, a, c} = v {h, a} + v {h, c} - lv v h + e := by
      have := F.Eac; rw [← he] at this; linarith
    have x_bd : v {h, b, d} = v {h, b} + v {h, d} - lv v h + e' := by
      have := F.Ebd; rw [← he'] at this; linarith
    have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
    have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
    have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
    have xm : x ∈ K := sK x ⟨mx, cutU H T mx (fun C => by rw [xa, xd]; linarith [ca C])
      (fun C => by rw [xb, xc]; linarith [cb C])⟩
    refine ⟨x, xm, ?_⟩
    rcases way with ⟨w1, w2⟩ | ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩
    · exact dom_triple nab (by rw [xh, xa, xb]; linarith) gh (by rw [xa]; linarith)
        (by rw [xb]; linarith)
    · exact dom_triple nac (by rw [xh, xa, xc]; linarith) gh (by rw [xa]; linarith)
        (by rw [xc]; linarith)
    · exact dom_triple nbd (by rw [xh, xb, xd]; linarith) gh (by rw [xb]; linarith)
        (by rw [xd]; linarith)
  have u1 : k0 + sa < e := by rw [hk0, hsa, he]; exact uns
  · obtain ⟨be0, hbe0⟩ : ∃ w, w = (D + 3 * k0 + (D - e) - sa) / 2 := ⟨_, rfl⟩
    have b0 : 0 ≤ be0 - (D - e) := by linarith
    by_cases on : sd = 0 ∧ be0 = sb
    · -- `z` is on `U`
      exfalso
      apply zK
      apply sK
      obtain ⟨s0, s1⟩ := on
      have g1 : max 0 (be0 - (D - e)) = sc := by rw [max_eq_right b0]; linarith
      have g2 : max 0 (sa - (D - e')) = 0 := max_eq_left (by linarith)
      refine ⟨⟨hz, k0, sa, sb, k00, by linarith, sa0, sb0, by linarith, ?_, by linarith,
        by linarith, by linarith, ?_, ?_⟩, fun i j C => P2 i j (C.ne).2.2⟩
      · rw [← hD, ← he, ← he', ← s1, g1, g2]; linarith
      · rw [← hD, ← he, ← s1, g1]; linarith
      · rw [← hD, ← he', g2]; linarith
    have pos : sb < be0 ∨ sc < be0 - (D - e) := by
      by_contra q
      rw [not_or, not_lt, not_lt] at q
      exact on ⟨by linarith, by linarith⟩
    have room : ∀ gap : ℝ, 0 < gap →
        ∃ eta, 0 < eta ∧ 4 * eta < e - k0 - sa ∧ 4 * eta < gap := by
      intro gap g0
      obtain ⟨eta, x1, x2⟩ := exists_between (show (0:ℝ) < min ((e - k0 - sa) / 4) (gap / 4) from
        lt_min (by linarith) (by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      exact ⟨eta, x1, by linarith, by linarith⟩
    have point : ∀ eta : ℝ, 0 < eta → 4 * eta < e - k0 - sa →
        (sb + eta < (D + 3 * (k0 + eta) + (D - e) - (sa + 2 * eta)) / 2 ∨
          sc + eta < (D + 3 * (k0 + eta) + (D - e) - (sa + 2 * eta)) / 2 - (D - e)) →
        ∃ x ∈ K, VNM.Dominates v x z := by
      intro eta eta0 small way
      obtain ⟨al, hal⟩ : ∃ w, w = sa + 2 * eta := ⟨_, rfl⟩
      obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e) - al) / 2 := ⟨_, rfl⟩
      rw [← hal, ← hbe] at way
      have g1 : max 0 (be - (D - e)) = be - (D - e) := max_eq_right (by linarith)
      have g2 : max 0 (al - (D - e')) = 0 := max_eq_left (by linarith)
      refine finish eta al be (be - (D - e)) 0 eta0 (by linarith) (by linarith) (by linarith)
        (by linarith) g1.symm g2.symm (by linarith) ?_ (fun C => (na C).elim) (fun _ => by linarith [jb])
      rcases way with w | w
      · exact Or.inl ⟨by linarith, w⟩
      · exact Or.inr (Or.inl ⟨by linarith, w, by linarith⟩)
    rcases pos with p | p
    · obtain ⟨eta, x1, x2, x3⟩ := room (be0 - sb) (by linarith)
      exact point eta x1 x2 (Or.inl (by linarith))
    · obtain ⟨eta, x1, x2, x3⟩ := room (be0 - (D - e) - sc) (by linarith)
      exact point eta x1 x2 (Or.inr (by linarith))

theorem unsafe_b (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (K : Set (Fin 5 → ℝ)) (sK : ∀ x, x ∈ U v h a b c d ∩ Cut v h → x ∈ K) (zK : z ∉ K)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (lz : Lev v h (z h))
    (nb : ¬ CutP v h b c)
    (uns : z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d}) :
    ∃ x ∈ K, VNM.Dominates v x z := by
  obtain ⟨ja, jb⟩ := ljP H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have sg := T.sig
  obtain ⟨D, hD⟩ : ∃ w, w = Ex v h {h, a, b} := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ w, w = Ex v h {h, a, c} := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ w, w = Ex v h {h, b, d} := ⟨_, rfl⟩
  rw [← hD, ← he] at e1
  rw [← he, ← he'] at e2
  rw [← he'] at e0
  rw [← hD, ← he, ← he'] at sg
  -- a point of `U`
  have mk : ∀ k al be : ℝ, 0 ≤ k → k ≤ e → 0 ≤ al → 0 ≤ be → al + be ≤ D + k →
      al + be + max 0 (be - (D - e)) + max 0 (al - (D - e')) = D + 3 * k →
      ∃ x ∈ U v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
        x b = v {h, b} - (lv v h + k) + be ∧
        x c = v {h, c} - (lv v h + k) + max 0 (be - (D - e)) ∧
        x d = v {h, d} - (lv v h + k) + max 0 (al - (D - e')) := by
    intro k al be k0 ke al0 be0 top tot
    rw [hD] at top tot ⊢
    rw [he] at ke tot ⊢
    rw [he'] at tot ⊢
    exact mkU H T k al be _ _ k0 ke al0 be0 top rfl rfl tot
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
  -- the point of `U` with excesses above `sig`
  have finish : ∀ eta al be ga de : ℝ, 0 < eta → k0 + eta ≤ e → 0 ≤ al → 0 ≤ be →
      al + be ≤ D + (k0 + eta) → ga = max 0 (be - (D - e)) → de = max 0 (al - (D - e')) →
      al + be + ga + de = D + 3 * (k0 + eta) →
      (sa + eta < al ∧ sb + eta < be) ∨ (sa + eta < al ∧ sc + eta < ga ∧
        al + ga ≤ e + (k0 + eta)) ∨ (sb + eta < be ∧ sd + eta < de ∧
        be + de ≤ e' + (k0 + eta)) →
      (CutP v h a d → 2 * (lv v h + (k0 + eta)) - v {h, a} - v {h, d} + v {a, d} ≤ al + de) →
      (CutP v h b c → 2 * (lv v h + (k0 + eta)) - v {h, b} - v {h, c} + v {b, c} ≤ be + ga) →
      ∃ x ∈ K, VNM.Dominates v x z := by
    intro eta al be ga de eta0 ke al0 be0 top eg ed tot way ca cb
    obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk (k0 + eta) al be (by linarith) ke al0 be0 top
      (by rw [← eg, ← ed]; exact tot)
    rw [← eg] at xc
    rw [← ed] at xd
    have gh : z h < x h := by rw [xh]; linarith
    have x_ab : v {h, a, b} = v {h, a} + v {h, b} - lv v h + D := by
      have := F.Eab; rw [← hD] at this; linarith
    have x_ac : v {h, a, c} = v {h, a} + v {h, c} - lv v h + e := by
      have := F.Eac; rw [← he] at this; linarith
    have x_bd : v {h, b, d} = v {h, b} + v {h, d} - lv v h + e' := by
      have := F.Ebd; rw [← he'] at this; linarith
    have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
    have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
    have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
    have xm : x ∈ K := sK x ⟨mx, cutU H T mx (fun C => by rw [xa, xd]; linarith [ca C])
      (fun C => by rw [xb, xc]; linarith [cb C])⟩
    refine ⟨x, xm, ?_⟩
    rcases way with ⟨w1, w2⟩ | ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩
    · exact dom_triple nab (by rw [xh, xa, xb]; linarith) gh (by rw [xa]; linarith)
        (by rw [xb]; linarith)
    · exact dom_triple nac (by rw [xh, xa, xc]; linarith) gh (by rw [xa]; linarith)
        (by rw [xc]; linarith)
    · exact dom_triple nbd (by rw [xh, xb, xd]; linarith) gh (by rw [xb]; linarith)
        (by rw [xd]; linarith)
  have u2 : k0 + sb < e' := by rw [hk0, hsb, he']; exact uns
  · obtain ⟨al0, hal0⟩ : ∃ w, w = (D + 3 * k0 + (D - e') - sb) / 2 := ⟨_, rfl⟩
    have a0 : 0 ≤ al0 - (D - e') := by linarith
    by_cases on : sc = 0 ∧ al0 = sa
    · exfalso
      apply zK
      apply sK
      obtain ⟨s0, s1⟩ := on
      have g1 : max 0 (sb - (D - e)) = 0 := max_eq_left (by linarith)
      have g2 : max 0 (al0 - (D - e')) = sd := by rw [max_eq_right a0]; linarith
      refine ⟨⟨hz, k0, sa, sb, k00, by linarith, sa0, sb0, by linarith, ?_, by linarith,
        by linarith, by linarith, ?_, ?_⟩, fun i j C => P2 i j (C.ne).2.2⟩
      · rw [← hD, ← he, ← he', ← s1, g1, g2]; linarith
      · rw [← hD, ← he, g1]; linarith
      · rw [← hD, ← he', ← s1, g2]; linarith
    have pos : sa < al0 ∨ sd < al0 - (D - e') := by
      by_contra q
      rw [not_or, not_lt, not_lt] at q
      exact on ⟨by linarith, by linarith⟩
    have room : ∀ gap : ℝ, 0 < gap →
        ∃ eta, 0 < eta ∧ 4 * eta < e' - k0 - sb ∧ 4 * eta < gap := by
      intro gap g0
      obtain ⟨eta, x1, x2⟩ := exists_between (show (0:ℝ) < min ((e' - k0 - sb) / 4) (gap / 4) from
        lt_min (by linarith) (by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      exact ⟨eta, x1, by linarith, by linarith⟩
    have point : ∀ eta : ℝ, 0 < eta → 4 * eta < e' - k0 - sb →
        (sa + eta < (D + 3 * (k0 + eta) + (D - e') - (sb + 2 * eta)) / 2 ∨
          sd + eta < (D + 3 * (k0 + eta) + (D - e') - (sb + 2 * eta)) / 2 - (D - e')) →
        ∃ x ∈ K, VNM.Dominates v x z := by
      intro eta eta0 small way
      obtain ⟨be, hbe⟩ : ∃ w, w = sb + 2 * eta := ⟨_, rfl⟩
      obtain ⟨al, hal⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e') - be) / 2 := ⟨_, rfl⟩
      rw [← hbe, ← hal] at way
      have g1 : max 0 (be - (D - e)) = 0 := max_eq_left (by linarith)
      have g2 : max 0 (al - (D - e')) = al - (D - e') := max_eq_right (by linarith)
      refine finish eta al be 0 (al - (D - e')) eta0 (by linarith) (by linarith) (by linarith)
        (by linarith) g1.symm g2.symm (by linarith) ?_ (fun _ => by linarith [ja]) (fun C => (nb C).elim)
      rcases way with w | w
      · exact Or.inl ⟨w, by linarith⟩
      · exact Or.inr (Or.inr ⟨by linarith, w, by linarith⟩)
    rcases pos with p | p
    · obtain ⟨eta, x1, x2, x3⟩ := room (al0 - sa) (by linarith)
      exact point eta x1 x2 (Or.inl (by linarith))
    · obtain ⟨eta, x1, x2, x3⟩ := room (al0 - (D - e') - sd) (by linarith)
      exact point eta x1 x2 (Or.inr (by linarith))

/-- **A cut P player with `sigma <= 0`.**  Partner demands: the `al = 0` two-bad points of `a`
(couple `a`) and of `b` (couple `b`), and that they serve their couple when more unsafe. -/
theorem p0_cut (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (K : Set (Fin 5 → ℝ)) (s1 : U v h a b c d ∩ Cut v h ⊆ K) (s2 : Low v h a b c d ⊆ K)
    (paa : CutP v h a d → PaP v h a b c d K) (pab : CutP v h b c → PaP v h b a d c K)
    (sra : CutP v h a d → SrvP v h a b c d K) (srb : CutP v h b c → SrvP v h b a d c K) :
    PropsT v h K (fun j t => Thr v h j t ∨ j = c ∨ j = d) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have sg := T.sig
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
  have joint : ∀ q x y w : Fin 5, [h, q, x, y, w].Nodup → CutP v h q w →
      (0 < Ex v h {h, q, x} ∧ 0 < Ex v h {h, q, y}) →
      (∀ u w' : Fin 5, [h, q, u, w', w].Nodup → 0 < Ex v h {h, q, u} → 0 < Ex v h {h, q, w'} →
        0 < 2 * v {h, q, u} + 2 * v {h, q, w'} + v {h, w} + v {q, w} - 3 * v {h, q} - 2 →
        0 < 2 * v {h, q, x} + 2 * v {h, q, y} + v {h, w} + v {q, w} - 3 * v {h, q} - 2) →
      0 < 2 * v {h, q, x} + 2 * v {h, q, y} + v {h, w} + v {q, w} - 3 * v {h, q} - 2 := by
    intro q x y w _ C _ f
    obtain ⟨u, w', m, bu, bw, J⟩ := C
    exact f u w' m bu bw J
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
  have sub : ∀ z : Fin 5 → ℝ, (∃ x ∈ K, VNM.Dominates v x z) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
  have na : [h, a, b, c, d].Nodup := n
  have nb : [h, b, a, d, c].Nodup := by
    simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
  have ms : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
    fun x y => tri_mem h x y
  refine ⟨fun z hz zK _ nl => ?_, fun j jh z hz zK _ zj lz lj nt => ?_,
    fun S Sc hS z hz zK _ P2 lz _ ns => ?_, fun t th z _ _ _ lz _ _ _ q => ?_⟩
  · refine sub z ?_
    obtain ⟨x, m, dm⟩ := lowerC H T z hz (fun q => zK (q.elim (fun a => s1 a) (fun a => s2 a))) nl
    exact ⟨x, m.elim (fun a => s1 a) (fun a => s2 a), dm⟩
  · -- (B1)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have nt1 : ¬ Thr v h j (z h) := fun a' => nt (Or.inl a')
    have jc : j ≠ c := fun a' => nt (Or.inr (Or.inl a'))
    have jd : j ≠ d := fun a' => nt (Or.inr (Or.inr a'))
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have jm : j = a ∨ j = b := by
      rcases m with r | r | r | r | r
      exacts [absurd r jh, Or.inl r, Or.inr r, absurd r jc, absurd r jd]
    rcases jm with r | r
    · rw [r] at zj lj
      have ze : z h < lv v h + Ex v h {h, a, c} := by
        refine not_le.1 fun q => nt1 (thr H T h1 (z h) j lz (fun _ => q) (fun q' => ?_)
          (Or.inl r))
        rcases q' with q' | q'
        · exact absurd (r.symm.trans q') ab
        · exact absurd (r.symm.trans q') ac
      by_cases C : CutP v h a d
      · refine sub z (pair_pts H na (Ja C) z L (lv_le _ _ lj) (by rw [La]; exact ze) zj K
          (fun y ly yL yw _ => ?_) (paa C))
        obtain ⟨x, t, e1, e2⟩ := tb_pt H na y ly yL yw
        exact ⟨x, s1 (tbPa H T t), e1, e2⟩
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min (show z h - lv v h < Ex v h {h, a, c} by linarith)
          (show z h - lv v h < v {h, a} - z a - lv v h by linarith))
      have a1 := k2.trans_le (min_le_left _ _)
      have a2 := k2.trans_le (min_le_right _ _)
      have kk : 0 ≤ k := by linarith
      obtain ⟨be, hbe⟩ : ∃ w, w = (Ex v h {h, a, b} + 3 * k +
          (Ex v h {h, a, b} - Ex v h {h, a, c})) / 2 := ⟨_, rfl⟩
      have g1 : max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) =
          be - (Ex v h {h, a, b} - Ex v h {h, a, c}) := max_eq_right (by linarith)
      have g2 : max 0 ((0:ℝ) - (Ex v h {h, a, b} - Ex v h {h, b, d})) = 0 :=
        max_eq_left (by linarith)
      obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mkU H T k 0 be _ 0 kk (by linarith) le_rfl
        (by linarith) (by linarith) g1.symm g2.symm (by linarith)
      have cx : x ∈ Cut v h := cutU H T mx (fun c' => (C c').elim)
        (fun _ => by have := (ljP H T).2; rw [xb, xc]; linarith)
      exact sub z ⟨x, s1 ⟨mx, cx⟩, dom_pair ha (by rw [xh, xa]; linarith) (by rw [xh]; linarith)
        (by rw [xa]; linarith)⟩
    · rw [r] at zj lj
      have ze : z h < lv v h + Ex v h {h, b, d} := by
        refine not_le.1 fun q => nt1 (thr H T h1 (z h) j lz (fun q' => ?_) (fun _ => q)
          (Or.inr (Or.inl r)))
        rcases q' with q' | q'
        · exact absurd (q'.symm.trans r) ab
        · exact absurd (r.symm.trans q') bd
      by_cases C : CutP v h b c
      · refine sub z (pair_pts H nb (Jb C) z L (lv_le _ _ lj) (by rw [Lb]; exact ze) zj K
          (fun y ly yL yw _ => ?_) (pab C))
        obtain ⟨x, t, e1, e2⟩ := tb_pt H nb y ly yL yw
        exact ⟨x, s1 (tbPb H T t), e1, e2⟩
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min (show z h - lv v h < Ex v h {h, b, d} by linarith)
          (show z h - lv v h < v {h, b} - z b - lv v h by linarith))
      have a1 := k2.trans_le (min_le_left _ _)
      have a2 := k2.trans_le (min_le_right _ _)
      have kk : 0 ≤ k := by linarith
      obtain ⟨al, hal⟩ : ∃ w, w = (Ex v h {h, a, b} + 3 * k +
          (Ex v h {h, a, b} - Ex v h {h, b, d})) / 2 := ⟨_, rfl⟩
      have g1 : max 0 ((0:ℝ) - (Ex v h {h, a, b} - Ex v h {h, a, c})) = 0 :=
        max_eq_left (by linarith)
      have g2 : max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) =
          al - (Ex v h {h, a, b} - Ex v h {h, b, d}) := max_eq_right (by linarith)
      obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mkU H T k al 0 0 _ kk (by linarith) (by linarith)
        le_rfl (by linarith) g1.symm g2.symm (by linarith)
      have cx : x ∈ Cut v h := cutU H T mx
        (fun _ => by have := (ljP H T).1; rw [xa, xd]; linarith) (fun c' => (C c').elim)
      exact sub z ⟨x, s1 ⟨mx, cx⟩, dom_pair hb (by rw [xh, xb]; linarith) (by rw [xh]; linarith)
        (by rw [xb]; linarith)⟩
  · -- (B2)
    refine sub z ?_
    have L := lv_le h _ (lz h)
    have uns : z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c} ∨
        z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d} := by
      by_contra q
      rw [not_or, not_lt, not_lt] at q
      exact ns (safe H T h1 z (lz h) S Sc hS P2 q.1 q.2)
    have sig := P2 h a ha
    have sigb := P2 h b hb
    rcases uns with u | u
    · by_cases C : CutP v h a d
      swap
      · exact unsafe_a H T z hz K (fun x m => s1 m) zK P2 (lz h) C u
      have U0 : 0 < Lc v h a b c d - z h - (z h + z a - v {h, a}) := by rw [La]; linarith
      by_cases side : v {a, d} - z a ≤ v {h, d} - z h
      · exact joint_case_ge H na z hz P2 L U0 side K (fun x t _ => s1 (tbPa H T t)) zK
      refine sra C z hz P2 (lv_le _ _ (lz a)) ?_ (not_le.1 side) zK
      have La' : Lc v a h b c d = Lc v h a b c d - v {h, d} + v {a, d} := by
        have c1 : ∀ x : Fin 5, ({a, h, x} : Finset (Fin 5)) = {h, a, x} := fun x =>
          Finset.insert_comm a h {x}
        unfold Lc; rw [c1, c1, Finset.pair_comm a h]; ring
      rw [La', Finset.pair_comm a h]; linarith [not_le.1 side]
    · by_cases C : CutP v h b c
      swap
      · exact unsafe_b H T z hz K (fun x m => s1 m) zK P2 (lz h) C u
      have U0 : 0 < Lc v h b a d c - z h - (z h + z b - v {h, b}) := by rw [Lb]; linarith
      by_cases side : v {b, c} - z b ≤ v {h, c} - z h
      · exact joint_case_ge H nb z hz P2 L U0 side K (fun x t _ => s1 (tbPb H T t)) zK
      refine srb C z hz P2 (lv_le _ _ (lz b)) ?_ (not_le.1 side) zK
      have Lb' : Lc v b h a d c = Lc v h b a d c - v {h, c} + v {b, c} := by
        have c1 : ∀ x : Fin 5, ({b, h, x} : Finset (Fin 5)) = {h, b, x} := fun x =>
          Finset.insert_comm b h {x}
        unfold Lc; rw [c1, c1, Finset.pair_comm b h]; ring
      rw [Lb', Finset.pair_comm b h]; linarith [not_le.1 side]
  · -- (B3)
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

/-- The pairs with the two fifth players are served by the core at every level above `l_h`. -/
theorem p0_pd (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (z : Fin 5 → ℝ) (lz : Lev v h (z h)) (w : Fin 5) (hw : w = c ∨ w = d) (hd : Thr v w h (z w))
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
    unfold Ex at dD e1 e2 sg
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

#print axioms p0_cut
#print axioms p0_pd

end P3

end VNM.Tops
