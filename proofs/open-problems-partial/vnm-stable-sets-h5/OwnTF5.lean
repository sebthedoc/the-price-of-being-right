import OwnFour5
import OwnP5
import NoH1ND5

/-!
# Own-piece stability of the tail and of the four-cycle (THEOREM-H5 [36], [40], [41])

For coalitions other than `hcd`, `v(hcd)` is lowered to excess zero: the game is then of type N or
P, and the theorems for those types apply with the dominators taken from `Hi`, which contains `Z`.
The coalition `hcd` and `Z` as a target are done directly, in the coordinates
`t = x_h - l`, `rho_j = x_h + x_j - v(hj)`.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace OP

theorem atHi (H : Game v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) {u : Fin 5 → ℝ}
    (hu : u ∈ Hi v h) : ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      Core (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := P3.facts H T
  have tot : u h + u a + u b + u c + u d = 1 := by rw [← sum5 u n, hu.1.1, H.univ]
  have gh := high_level H hu
  have pr : ∀ j, h ≠ j → v {h, j} ≤ u h + u j := hu.2.1
  have pa := pr a ha
  have pb := pr b hb
  have pc := pr c hc
  have pd := pr d hd
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
  have t1 := hu.2.2 a b nab
  have t2 := hu.2.2 a c nac
  have t3 := hu.2.2 b d nbd
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebd := F.Ebd
  refine ⟨lv v h - u h, u a - v {h, a} + lv v h, u b - v {h, b} + lv v h,
    u c - v {h, c} + lv v h, u d - v {h, d} + lv v h,
    ⟨by ring, by ring, by ring, by ring, by ring⟩, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem atPtHi (H : Game v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) {u : Fin 5 → ℝ}
    (hu : u ∈ Hi v h ∪ (P3.U v h a b c d ∪ P3.Low v h a b c d)) :
    ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      Pt (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd := by
  rcases hu with q | q | q
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atHi H T q
    exact ⟨m, ja, jb, jc, jd, A, Or.inl k⟩
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atU q
    exact ⟨m, ja, jb, jc, jd, A, Or.inr (Or.inl k)⟩
  · obtain ⟨m, ja, jb, jc, jd, A, -, k⟩ := atL q
    exact ⟨m, ja, jb, jc, jd, A, Or.inr (Or.inr k)⟩

end OP

/-- (I1) with the dominators taken from `Hi`. -/
theorem ownP_hi (H : Game v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) :
    OwnHi v h (P3.U v h a b c d ∪ P3.Low v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := P3.facts H T
  obtain ⟨m, xa, xb, xc, xd, ⟨x1, x2, x3, x4, x5⟩, X⟩ := OP.atPtHi H T hx
  obtain ⟨k, ya, yb, yc, yd, ⟨y1, y2, y3, y4, y5⟩, Y⟩ := OP.atK hy
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebd := F.Ebd
  have gh : y h < x h := by
    refine gt h ?_
    rcases hS with bad | ⟨-, j, -, rfl⟩
    · rw [bads, Finset.mem_filter] at bad
      rcases T.only S bad.1 bad.2 with r | r | r <;> rw [r] <;> simp
    · simp
  refine OP.all (P3.par T) X Y (by linarith) ?_
  rcases hS with bad | ⟨yl, j, jh, rfl⟩
  · refine Or.inl ?_
    rw [bads, Finset.mem_filter] at bad
    rcases T.only S bad.1 bad.2 with rfl | rfl | rfl
    · rw [sum3 x h a b (by simp [ha, hb, ab])] at le
      have g1 := gt a (by simp)
      have g2 := gt b (by simp)
      exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · rw [sum3 x h a c (by simp [ha, hc, ac])] at le
      have g1 := gt a (by simp)
      have g2 := gt c (by simp)
      exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · rw [sum3 x h b d (by simp [hb, hd, bd])] at le
      have g1 := gt b (by simp)
      have g2 := gt d (by simp)
      exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)
  · refine Or.inr (Or.inl ⟨by linarith, ?_⟩)
    rw [Finset.sum_pair jh.symm] at le
    have g1 := gt j (by simp)
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl jh
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

namespace OG

theorem atHi (H : Game v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) {u : Fin 5 → ℝ}
    (hu : u ∈ Hi v h) : ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      Core (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
        m ja jb jc jd := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := PG.facts H T
  have tot : u h + u a + u b + u c + u d = 1 := by rw [← sum5 u n, hu.1.1, H.univ]
  have gh := high_level H hu
  have pr : ∀ j, h ≠ j → v {h, j} ≤ u h + u j := hu.2.1
  have pa := pr a ha
  have pb := pr b hb
  have pc := pr c hc
  have pd := pr d hd
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have t1 := hu.2.2 a b nab
  have t2 := hu.2.2 a c nac
  have t3 := hu.2.2 b d nbd
  have t4 := hu.2.2 c d ncd
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebd := F.Ebd
  have Ecd : Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h := by
    unfold Ex; rw [X_triple h c d ncd]
  refine ⟨lv v h - u h, u a - v {h, a} + lv v h, u b - v {h, b} + lv v h,
    u c - v {h, c} + lv v h, u d - v {h, d} + lv v h,
    ⟨by ring, by ring, by ring, by ring, by ring⟩, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem atPtHi (H : Game v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) {u : Fin 5 → ℝ}
    (hu : u ∈ Hi v h ∪ (PG.Upp v h a b c d ∪ PG.Low v h a b c d)) :
    ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      (Core (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
          m ja jb jc jd ∨
        Up (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
          m ja jb jc jd ∨
        PG.InG (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd) := by
  rcases hu with q | q | q
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atHi H T q
    exact ⟨m, ja, jb, jc, jd, A, Or.inl k⟩
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atU q
    exact ⟨m, ja, jb, jc, jd, A, Or.inr (Or.inl k)⟩
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atL q
    exact ⟨m, ja, jb, jc, jd, A, Or.inr (Or.inr k)⟩

end OG

/-- (I1) with the dominators taken from `Hi`. -/
theorem ownPG_hi (H : Game v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) :
    OwnHi v h (PG.Upp v h a b c d ∪ PG.Low v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := PG.facts H T
  obtain ⟨m, xa, xb, xc, xd, ⟨x1, x2, x3, x4, x5⟩, X⟩ := OG.atPtHi H T hx
  obtain ⟨k, ya, yb, yc, yd, ⟨y1, y2, y3, y4, y5⟩, Y⟩ := OG.atK hy
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebd := F.Ebd
  have gh : y h < x h := by
    refine gt h ?_
    rcases hS with bad | ⟨-, j, -, rfl⟩
    · rw [bads, Finset.mem_filter] at bad
      rcases T.only S bad.1 bad.2 with r | r | r <;> rw [r] <;> simp
    · simp
  refine OG.all (PG.par T) (OG.rle T) X Y (by linarith) ?_
  unfold OG.Coal
  rcases hS with bad | ⟨yl, j, jh, rfl⟩
  · rw [bads, Finset.mem_filter] at bad
    rcases T.only S bad.1 bad.2 with rfl | rfl | rfl
    · rw [sum3 x h a b (by simp [ha, hb, ab])] at le
      have g1 := gt a (by simp)
      have g2 := gt b (by simp)
      exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · rw [sum3 x h a c (by simp [ha, hc, ac])] at le
      have g1 := gt a (by simp)
      have g2 := gt c (by simp)
      exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · rw [sum3 x h b d (by simp [hb, hd, bd])] at le
      have g1 := gt b (by simp)
      have g2 := gt d (by simp)
      exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
  · rw [Finset.sum_pair jh.symm] at le
    have g1 := gt j (by simp)
    have k0 : 0 < k := by linarith
    refine Or.inr (Or.inr (Or.inr ?_))
    have q : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at q
    rcases q with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl jh
    · exact Or.inl ⟨k0, by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨k0, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k0, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k0, by linarith, by linarith⟩)))

/-! ## Coordinates and `Z` -/

/-- `t = x_h - l`, `rho_j = x(hj) - v(hj)`, and the total. -/
structure Co (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) (x : Fin 5 → ℝ)
    (t al be ga de : ℝ) : Prop where
  xh : x h = lv v h + t
  xa : x a = v {h, a} - (lv v h + t) + al
  xb : x b = v {h, b} - (lv v h + t) + be
  xc : x c = v {h, c} - (lv v h + t) + ga
  xd : x d = v {h, d} - (lv v h + t) + de
  tot : al + be + ga + de = Ex v h {h, a, b} + 3 * t

theorem coOf (H : Game v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) {x : Fin 5 → ℝ}
    (hx : x ∈ VNM.imputations v) (g : 3 * fv v h = v {h, a} + v {h, b} + v {h, c} + v {h, d} - 1)
    (D : Ex v h {h, a, b} = 3 * (lv v h - fv v h)) :
    Co v h a b c d x (x h - lv v h) (x h + x a - v {h, a}) (x h + x b - v {h, b})
      (x h + x c - v {h, c}) (x h + x d - v {h, d}) := by
  have tot : x h + x a + x b + x c + x d = 1 := by rw [← sum5 x n, hx.1, H.univ]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by linarith⟩

/-- The rows of `Z`. -/
def ZS (D r t al be ga de : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ r ∧ 0 ≤ al ∧ 0 ≤ be ∧ 0 ≤ ga ∧ 0 ≤ de ∧ al + be = D + t

theorem atZ {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) {x : Fin 5 → ℝ}
    (hx : x ∈ ZK v h a b c d) {t al be ga de : ℝ} (C : Co v h a b c d x t al be ga de)
    (D : v {h, a, b} = v {h, a} + v {h, b} - lv v h + Ex v h {h, a, b}) :
    ZS (Ex v h {h, a, b}) (Ex v h {h, c, d}) t al be ga de := by
  obtain ⟨-, l1, l2, pa, pb, pc, pd, ab, -⟩ := hx
  obtain ⟨xh, xa, xb, xc, xd, -⟩ := C
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

/-- `Z` holds every pair and, once `v(hcd)` is lowered, every triple through `h`. -/
theorem zk_hi (H : Game v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup)
    {w : Finset (Fin 5) → ℝ} (imp : VNM.imputations w = VNM.imputations v)
    (pr : ∀ j, h ≠ j → w {h, j} = v {h, j}) (tri : ∀ S, S ≠ {h, c, d} → w S = v S)
    (cdv : w {h, c, d} ≤ v {h, c} + v {h, d} - lv v h) : ZK v h a b c d ⊆ Hi w h := by
  intro x hx
  obtain ⟨xi, l1, l2, pa, pb, pc, pd, ab, ac, ad, bc, bd⟩ := hx
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab', ac', ad'⟩, ⟨bc', bd'⟩, cd'⟩ := n0
  have tot : x h + x a + x b + x c + x d = 1 := by rw [← sum5 x n, xi.1, H.univ]
  have four : ∀ j, h ≠ j → j = a ∨ j = b ∨ j = c ∨ j = d := by
    intro j hj
    have q : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at q
    exact q.resolve_left hj.symm
  refine ⟨imp ▸ xi, fun j hj => ?_, fun i j m => ?_⟩
  · rw [pr j hj]
    rcases four j hj with rfl | rfl | rfl | rfl <;> assumption
  have lab := arm_le_lv (v := v) (h := h) (j := a) (k := b) (x := c) (y := d) n
  have key : ∀ S : Finset (Fin 5), S = {h, a, b} ∨ S = {h, a, c} ∨ S = {h, a, d} ∨
      S = {h, b, c} ∨ S = {h, b, d} ∨ S = {h, c, d} → w S ≤ ∑ k ∈ S, x k := by
    intro S hS
    have le : S ≠ {h, c, d} → v S ≤ ∑ k ∈ S, x k → w S ≤ ∑ k ∈ S, x k :=
      fun q r => tri S q ▸ r
    by_cases e : S = {h, c, d}
    · rw [e, sum3 x h c d (by simp [hc, hd, cd'])]
      exact cdv.trans (by linarith)
    refine le e ?_
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [sum3 x h a b (by simp [ha, hb, ab'])]; exact ab.ge
    · rw [sum3 x h a c (by simp [ha, hc, ac'])]; exact ac
    · rw [sum3 x h a d (by simp [ha, hd, ad'])]; exact ad
    · rw [sum3 x h b c (by simp [hb, hc, bc'])]; exact bc
    · rw [sum3 x h b d (by simp [hb, hd, bd'])]; exact bd
    · exact absurd rfl e
  have m0 := m
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at m0
  obtain ⟨⟨hi, hj⟩, ij⟩ := m0
  have := key {h, i, j} (by
    rcases four i hi with rfl | rfl | rfl | rfl <;> rcases four j hj with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl ij
        | (simp only [Finset.pair_comm, true_or, or_true]))
  rwa [sum3 x h i j m] at this

/-- Through `hcd` a dominator that holds `hab` needs a target short at `hab`. -/
theorem hcd_hold {D r tx ax bx cx dx ty ay cy dy by' : ℝ}
    (totx : ax + bx + cx + dx = D + 3 * tx) (toty : ay + by' + cy + dy = D + 3 * ty)
    (hold : D + tx ≤ ax + bx) (y : ay + by' ≤ D + ty ∨ ty + r ≤ cy + dy)
    (le : cx + dx ≤ tx + r) (gh : ty < tx) (gc : cy - ty < cx - tx) (gd : dy - ty < dx - tx) :
    False := by
  rcases y with y | y <;> linarith

/-! ## The tail -/

namespace TL

theorem tail_upper (H : Game v) {h a b c d : Fin 5} (T : TailT v h a b c d)
    (EE : W3.EE v h a b c < 0) {u : Fin 5 → ℝ}
    (hu : u ∈ W3.W v h a b c d ∪ N3.Low v h a b c d) :
    u h + u a + u b ≤ v {h, a, b} ∧ u d = v {h, d} - max (lv v h) (u h) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h := by
    unfold Ex; rw [X_triple h a b (by simp [ha, hb, ab])]
  have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  have l1 := T.le1
  have l2 := T.le2
  have p3 := T.bbc
  rcases hu with hu | hu
  · obtain ⟨-, k, s, k0, ke, ⟨t, mu, two, mu0, st⟩, tot, xh, xd, rho⟩ := hu
    have r0 := (rho 0).1
    have x0 := (rho 0).2
    have r1 := (rho 1).1
    have x1 := (rho 1).2
    have r2 := (rho 2).1
    have De : W3.De v h a b = Ex v h {h, a, b} := rfl
    have e0 : W3.ex v h a b c 0 = Ex v h {h, b, c} := rfl
    have e1 : W3.ex v h a b c 1 = Ex v h {h, a, c} := rfl
    have e2 : W3.ex v h a b c 2 = Ex v h {h, a, b} := rfl
    have P0 : W3.P a b c 0 = a := rfl
    have P1 : W3.P a b c 1 = b := rfl
    rw [De, e0, P0] at x0
    rw [De, e1, P1] at x1
    rw [De, e0] at r0
    rw [De, e1] at r1
    rw [De, e2] at r2
    have s2 : 0 ≤ s 2 := by
      by_cases q : t = 2
      · have a0 := two 0 (by rw [q]; decide)
        have a1 := two 1 (by rw [q]; decide)
        rw [q] at st
        linarith
      · rw [two 2 (Ne.symm q)]; exact mu0
    constructor
    · rw [x0, x1]; linarith
    · rw [xd, xh, max_eq_right (by linarith)]
  · obtain ⟨-, m, sp, sq, sr, mg, I, f1, f2, f3, f4, f5⟩ := hu
    obtain ⟨m0, I⟩ := I
    constructor
    · rw [f1, f5, f4]
      rcases I with I | I | I | I | I
      all_goals
        repeat' obtain ⟨_, I⟩ := I
        linarith
    · rw [f2, f1, max_eq_left (by linarith)]

/-- **Own-piece stability of the tail**: bad triples (`hcd` included) and pairs. -/
theorem ownTail (H : Game v) {h a b c d : Fin 5} (T : TailT v h a b c d)
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c}) :
    OwnStable v h (W3.W v h a b c d ∪ N3.Low v h a b c d ∪ ZK v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := zdata H T h5a h5b h5c
  have EEneg : W3.EE v h a b c < 0 := by
    have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    have := Z.sc
    have := Z.r0
    linarith
  have gh : y h < x h := by
    refine gt h ?_
    rcases hS with bad | ⟨-, j, -, rfl⟩
    · rw [bads, Finset.mem_filter] at bad
      have := bad.1
      simp only [tri, Finset.mem_filter] at this
      exact this.2
    · simp
  by_cases e : S = {h, c, d}
  · rw [e, sum3 x h c d (by simp [hc, hd, cd])] at le
    rw [e] at gt
    have gc := gt c (by simp)
    have gd := gt d (by simp)
    have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
    have yT : y h + y a + y b ≤ v {h, a, b} := by
      rcases hy with q | q
      · exact (tail_upper H T EEneg q).1
      · exact q.2.2.2.2.2.2.2.1.le
    have xi : x ∈ VNM.imputations v := by
      rcases hx with q | (q | q) | q
      · exact q.1
      · exact q.1
      · exact q.1
      · exact q.1
    have yi : y ∈ VNM.imputations v := by
      rcases hy with (q | q) | q
      · exact q.1
      · exact q.1
      · exact q.1
    have sx : x h + x a + x b + x c + x d = 1 := by rw [← sum5 x n, xi.1, H.univ]
    have sy : y h + y a + y b + y c + y d = 1 := by rw [← sum5 y n, yi.1, H.univ]
    have hold : v {h, a, b} ≤ x h + x a + x b → False := fun q => by linarith
    have piece : x ∈ W3.W v h a b c d ∪ N3.Low v h a b c d → False := by
      intro q
      have xd := (tail_upper H T EEneg q).2
      have yd : v {h, d} - max (lv v h) (y h) ≤ y d := by
        rcases hy with r | r
        · exact (tail_upper H T EEneg r).2.ge
        · obtain ⟨-, -, -, -, -, -, pd, -⟩ := r
          have := le_max_right (lv v h) (y h)
          linarith
      have := max_le_max (le_refl (lv v h)) gh.le
      linarith
    rcases hx with q | q | q
    · have := q.2 {h, a, b}
      rw [sum3 x h a b nab] at this
      exact hold this
    · exact piece q
    · exact hold q.2.2.2.2.2.2.2.1.ge
  have le' : ∑ i ∈ S, x i ≤ cut v h c d S := (cut_ne (v := v) e).symm ▸ le
  rcases hy with yP | yZ
  swap
  · have held : v S ≤ ∑ i ∈ S, y i := by
      obtain ⟨-, -, -, pa, pb, pc, pd, Tab, Tac, -, Tbc, -⟩ := yZ
      rcases hS with bad | ⟨-, j, jh, rfl⟩
      · rw [bads, Finset.mem_filter] at bad
        rcases T.only S bad.1 bad.2 with r | r | r | r
        · rw [r, sum3 y h a b (by simp [ha, hb, ab])]; exact Tab.ge
        · rw [r, sum3 y h a c (by simp [ha, hc, ac])]; exact Tac
        · rw [r, sum3 y h b c (by simp [hb, hc, bc])]; exact Tbc
        · exact absurd r e
      · rw [Finset.sum_pair jh.symm]
        have q : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
        simp only [Finset.mem_insert, Finset.mem_singleton] at q
        rcases q with q | q | q | q | q
        · exact absurd q jh
        all_goals rw [q]; assumption
    have ne : S.Nonempty := by
      refine ⟨h, ?_⟩
      rcases hS with bad | ⟨-, j, -, rfl⟩
      · rw [bads, Finset.mem_filter] at bad
        have := bad.1
        simp only [tri, Finset.mem_filter] at this
        exact this.2
      · simp
    have := Finset.sum_lt_sum_of_nonempty ne gt
    linarith
  have H' := cut_game H T
  have T' := cut_three H T
  have EE' : W3.EE (cut v h c d) h a b c < 0 := by
    obtain ⟨e1, e2, e3⟩ := cut_exs H T
    have : W3.EE (cut v h c d) h a b c = W3.EE v h a b c := by unfold W3.EE; rw [e1, e2, e3]
    rw [this]; exact EEneg
  refine ownN_hi H' T' EE' x ?_ y ?_ S ?_ le' gt
  · rw [cut_W H T, cut_Low H T]
    rcases hx with q | q | q
    · refine Or.inl (core_hi ⟨(cut_imp (v := v) T).symm ▸ q.1, fun U => ?_⟩)
      exact le_trans (cut_le T U) (q.2 U)
    · exact Or.inr q
    · refine Or.inl (zk_hi H n (cut_imp T) (fun j hj => cut_pair n hj) (fun U q => cut_ne q) ?_ q)
      have z := cut_ex_cd H T
      unfold Ex at z
      rw [X_triple h c d (by simp [hc, hd, cd]), cut_pair n hc, cut_pair n hd, cut_lv H T] at z
      linarith
  · rw [cut_W H T, cut_Low H T]; exact yP
  · rcases hS with bad | pr
    · refine Or.inl ?_
      rw [bads, Finset.mem_filter] at bad ⊢
      exact ⟨bad.1, (cut_ex H T e).symm ▸ bad.2⟩
    · refine Or.inr ?_
      rwa [cut_lv H T]

end TL

/-! ## The four-cycle, `sigma <= 0` -/

namespace FL

/-- Rows of `U` in `(t, rho)`. -/
def US (D e e' t al be ga de : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ e ∧ 0 ≤ al ∧ 0 ≤ be ∧ al + be ≤ D + t ∧ ga = max 0 (be - (D - e)) ∧
    de = max 0 (al - (D - e'))

/-- Rows of a lower piece: `t = -m`, `rho_j = j - m`. -/
def LS (D e e' t al be ga de : ℝ) : Prop :=
  ∃ m ja jb jc jd : ℝ, P3.InP D e e' m ja jb jc jd ∧ t = -m ∧ al = ja - m ∧ be = jb - m ∧
    ga = jc - m ∧ de = jd - m

structure Nm (D e e' r : ℝ) : Prop where
  e'0 : 0 < e'
  e'e : e' ≤ e
  eD : e ≤ D
  sg : e + e' ≤ D
  r0 : 0 < r
  rD : r ≤ D

theorem pieces4 {D e e' r tx ax bx cx dx ty ay by' cy dy : ℝ} (N : Nm D e e' r)
    (x : US D e e' tx ax bx cx dx ∨ LS D e e' tx ax bx cx dx)
    (y : US D e e' ty ay by' cy dy ∨ LS D e e' ty ay by' cy dy ∨ ZS D r ty ay by' cy dy)
    (totx : ax + bx + cx + dx = D + 3 * tx) (toty : ay + by' + cy + dy = D + 3 * ty)
    (le : cx + dx ≤ tx + r) (gh : ty < tx) (gc : cy - ty < cx - tx) (gd : dy - ty < dx - tx) :
    False := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := N
  rcases x with ⟨x1, x2, x3, x4, x5, x6, x7⟩ | ⟨mx, ja, jb, jc, jd, ⟨m0, I⟩, t1, t2, t3, t4, t5⟩
  · rcases max_choice (0:ℝ) (bx - (D - e)) with p | p <;>
      rcases max_choice (0:ℝ) (ax - (D - e')) with q | q <;>
      rw [p] at x6 <;> rw [q] at x7 <;>
      (have := le_max_left (0:ℝ) (bx - (D - e))
       have := le_max_left (0:ℝ) (ax - (D - e'))
       have := le_max_right (0:ℝ) (bx - (D - e))
       have := le_max_right (0:ℝ) (ax - (D - e'))
       rcases y with ⟨y1, y2, y3, y4, y5, y6, y7⟩ |
          ⟨my, ka, kb, kc, kd, ⟨k0, J⟩, u1, u2, u3, u4, u5⟩ | ⟨z1, z2, z3, z4, z5, z6, z7⟩
       · have := le_max_left (0:ℝ) (by' - (D - e))
         have := le_max_left (0:ℝ) (ay - (D - e'))
         linarith
       · rcases J with J | J | J | J | J | J <;>
           (repeat' obtain ⟨_, J⟩ := J) <;> linarith
       · linarith)
  · rcases y with ⟨y1, y2, y3, y4, y5, y6, y7⟩ |
        ⟨my, ka, kb, kc, kd, ⟨k0, J⟩, u1, u2, u3, u4, u5⟩ | ⟨z1, z2, z3, z4, z5, z6, z7⟩
    · linarith
    · rcases I with I | I | I | I | I | I <;> rcases J with J | J | J | J | J | J <;>
        (repeat' obtain ⟨_, I⟩ := I) <;> (repeat' obtain ⟨_, J⟩ := J) <;> linarith
    · linarith

theorem lower_hab {D e e' m ja jb jc jd : ℝ} (N : Nm D e e' D)
    (I : P3.InP D e e' m ja jb jc jd) : ja + jb ≤ D + m := by
  obtain ⟨n1, n2, n3, n4, -, -⟩ := N
  obtain ⟨m0, I⟩ := I
  rcases I with I | I | I | I | I | I <;> (repeat' obtain ⟨_, I⟩ := I) <;> linarith

/-- **Own-piece stability of the four-cycle with `sigma <= 0`**: bad triples and pairs. -/
theorem ownFourP (H : Game v) {h a b c d : Fin 5} (T : FourT v h a b c d) :
    OwnStable v h (P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have gh : y h < x h := by
    refine gt h ?_
    rcases hS with bad | ⟨-, j, -, rfl⟩
    · rw [bads, Finset.mem_filter] at bad
      have := bad.1
      simp only [tri, Finset.mem_filter] at this
      exact this.2
    · simp
  by_cases e : S = {h, c, d}
  · rw [e, sum3 x h c d (by simp [hc, hd, cd])] at le
    rw [e] at gt
    have gc := gt c (by simp)
    have gd := gt d (by simp)
    have F := P3.facts (cut_game H T) (cut_bad H T)
    obtain ⟨e1, e2, e3⟩ := cut_exs H T
    have f3 : 3 * fv v h = v {h, a} + v {h, b} + v {h, c} + v {h, d} - 1 := by
      unfold fv; rw [show (Finset.univ.erase h : Finset (Fin 5)) = {a, b, c, d} by
        have key : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup →
            Finset.univ.erase h = {a, b, c, d} := by decide +kernel
        exact key h a b c d n]
      rw [Finset.sum_insert (by simp [ab, ac, ad]), Finset.sum_insert (by simp [bc, bd]),
        Finset.sum_pair cd]
      ring
    have D : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
      have q := F.dD
      rw [e1, cut_lv H T] at q
      have f' : fv (cut v h c d) h = fv v h := by
        unfold fv
        rw [Finset.sum_congr rfl fun j hj => cut_pair n (Finset.ne_of_mem_erase hj).symm]
      rwa [f'] at q
    have Eab : v {h, a, b} = v {h, a} + v {h, b} - lv v h + Ex v h {h, a, b} := by
      unfold Ex; rw [X_triple h a b (by simp [ha, hb, ab])]; ring
    have Ecd : v {h, c, d} = v {h, c} + v {h, d} - lv v h + Ex v h {h, c, d} := by
      unfold Ex; rw [X_triple h c d (by simp [hc, hd, cd])]; ring
    have N : Nm (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d}) :=
      ⟨T.bbd, T.le2, T.le1, T.sig, T.bcd, T.lecd⟩
    have N' : Nm (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, a, b}) :=
      ⟨T.bbd, T.le2, T.le1, T.sig, T.bab, le_rfl⟩
    have imp : ∀ u ∈ P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d,
        u ∈ VNM.imputations v := by
      rintro u ((q | q) | q) <;> exact q.1
    have xi : x ∈ VNM.imputations v := by
      rcases hx with q | q
      · exact q.1
      · exact imp x q
    have Cx := coOf H n xi f3 D
    have Cy := coOf H n (imp y hy) f3 D
    -- every piece has its rows
    have rows : ∀ u ∈ P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d,
        ∀ t al be ga de, Co v h a b c d u t al be ga de →
        US (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) t al be ga de ∨
        LS (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) t al be ga de ∨
        ZS (Ex v h {h, a, b}) (Ex v h {h, c, d}) t al be ga de := by
      rintro u hu t al be ga de C
      obtain ⟨xh, xa, xb, xc, xd, -⟩ := id C
      rcases hu with (q | q) | q
      · obtain ⟨-, k, al', be', k0, ke, a0, b0, top, -, f1, f2, f3', f4, f5⟩ := q
        have tk : t = k := by linarith
        have A : al = al' := by linarith
        have B : be = be' := by linarith
        subst tk A B
        exact Or.inl ⟨k0, ke, a0, b0, top, by linarith, by linarith⟩
      · obtain ⟨-, m, ja, jb, jc, jd, mg, I, f1, f2, f3', f4, f5⟩ := q
        exact Or.inr (Or.inl ⟨m, ja, jb, jc, jd, I, by linarith, by linarith, by linarith,
          by linarith, by linarith⟩)
      · exact Or.inr (Or.inr (atZ n q C Eab))
    have yr := rows y hy _ _ _ _ _ Cy
    have lec : (x h + x c - v {h, c}) + (x h + x d - v {h, d}) ≤
        (x h - lv v h) + Ex v h {h, c, d} := by linarith
    have yab : (y h + y a - v {h, a}) + (y h + y b - v {h, b}) ≤
        Ex v h {h, a, b} + (y h - lv v h) := by
      rcases yr with q | ⟨m, ja, jb, jc, jd, I, t1, t2, t3, -⟩ | q
      · exact q.2.2.2.2.1
      · have := lower_hab N' I
        linarith
      · exact q.2.2.2.2.2.2.le
    have hold : v {h, a, b} ≤ x h + x a + x b → False := fun q =>
      hcd_hold Cx.tot Cy.tot (r := Ex v h {h, c, d}) (by linarith) (Or.inl yab) lec
        (by linarith) (by linarith) (by linarith)
    have piece : x ∈ P3.U v h a b c d ∪ P3.Low v h a b c d → False := by
      intro q
      have xr : US (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (x h - lv v h)
            (x h + x a - v {h, a}) (x h + x b - v {h, b}) (x h + x c - v {h, c})
            (x h + x d - v {h, d}) ∨
          LS (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (x h - lv v h)
            (x h + x a - v {h, a}) (x h + x b - v {h, b}) (x h + x c - v {h, c})
            (x h + x d - v {h, d}) := by
        obtain ⟨xh, xa, xb, xc, xd, -⟩ := id Cx
        rcases q with q | q
        · obtain ⟨-, k, al', be', k0, ke, a0, b0, top, -, f1, f2, f3', f4, f5⟩ := q
          have tk : x h - lv v h = k := by linarith
          have A : x h + x a - v {h, a} = al' := by linarith
          have B : x h + x b - v {h, b} = be' := by linarith
          rw [tk, A, B]
          exact Or.inl ⟨k0, ke, a0, b0, top, by linarith, by linarith⟩
        · obtain ⟨-, m, ja, jb, jc, jd, mg, I, f1, f2, f3', f4, f5⟩ := q
          exact Or.inr ⟨m, ja, jb, jc, jd, I, by linarith, by linarith, by linarith,
            by linarith, by linarith⟩
      exact pieces4 N xr yr Cx.tot Cy.tot lec (by linarith) (by linarith) (by linarith)
    rcases hx with q | q | q
    · have := q.2 {h, a, b}
      rw [sum3 x h a b (by simp [ha, hb, ab])] at this
      exact hold this
    · exact piece q
    · exact hold q.2.2.2.2.2.2.2.1.ge
  have le' : ∑ i ∈ S, x i ≤ cut v h c d S := (cut_ne (v := v) e).symm ▸ le
  rcases hy with yP | yZ
  swap
  · have held : v S ≤ ∑ i ∈ S, y i := by
      obtain ⟨-, -, -, pa, pb, pc, pd, Tab, Tac, -, -, Tbd⟩ := yZ
      rcases hS with bad | ⟨-, j, jh, rfl⟩
      · rw [bads, Finset.mem_filter] at bad
        rcases T.only S bad.1 bad.2 with r | r | r | r
        · rw [r, sum3 y h a b (by simp [ha, hb, ab])]; exact Tab.ge
        · rw [r, sum3 y h a c (by simp [ha, hc, ac])]; exact Tac
        · rw [r, sum3 y h b d (by simp [hb, hd, bd])]; exact Tbd
        · exact absurd r e
      · rw [Finset.sum_pair jh.symm]
        have q : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
        simp only [Finset.mem_insert, Finset.mem_singleton] at q
        rcases q with q | q | q | q | q
        · exact absurd q jh
        all_goals rw [q]; assumption
    have ne : S.Nonempty := by
      refine ⟨h, ?_⟩
      rcases hS with bad | ⟨-, j, -, rfl⟩
      · rw [bads, Finset.mem_filter] at bad
        have := bad.1
        simp only [tri, Finset.mem_filter] at this
        exact this.2
      · simp
    have := Finset.sum_lt_sum_of_nonempty ne gt
    linarith
  have H' := cut_game H T
  have T' := cut_bad H T
  refine ownP_hi H' T' x ?_ y ?_ S ?_ le' gt
  · rw [cut_U H T, cut_Low H T]
    rcases hx with q | q | q
    · refine Or.inl (core_hi ⟨(cut_imp (v := v) T).symm ▸ q.1, fun U => ?_⟩)
      exact le_trans (cut_le T U) (q.2 U)
    · exact Or.inr q
    · refine Or.inl (zk_hi H n (cut_imp T) (fun j hj => cut_pair n hj) (fun U q => cut_ne q) ?_ q)
      have z := cut_ex_cd H T
      unfold Ex at z
      rw [X_triple h c d (by simp [hc, hd, cd]), cut_pair n hc, cut_pair n hd, cut_lv H T] at z
      linarith
  · rw [cut_U H T, cut_Low H T]; exact yP
  · rcases hS with bad | pr
    · refine Or.inl ?_
      rw [bads, Finset.mem_filter] at bad ⊢
      exact ⟨bad.1, (cut_ex H T e).symm ▸ bad.2⟩
    · refine Or.inr ?_
      rwa [cut_lv H T]

end FL

/-! ## The four-cycle, `sigma > 0` -/

namespace FG

def U4 (D e e' r t al be ga de : ℝ) : Prop := InUp4 D e e' r t al be ga de

def LG (D e e' t al be ga de : ℝ) : Prop :=
  ∃ m ja jb jc jd : ℝ, PG.InG D e e' m ja jb jc jd ∧ t = -m ∧ al = ja - m ∧ be = jb - m ∧
    ga = jc - m ∧ de = jd - m

structure Nm4 (D e e' r : ℝ) : Prop where
  e'0 : 0 < e'
  e'e : e' ≤ e
  eD : e ≤ D
  sg : D < e + e'
  r0 : 0 < r
  rD : r ≤ D

theorem pieces4 {D e e' r tx ax bx cx dx ty ay by' cy dy : ℝ} (N : Nm4 D e e' r)
    (x : U4 D e e' r tx ax bx cx dx ∨ LG D e e' tx ax bx cx dx)
    (y : U4 D e e' r ty ay by' cy dy ∨ LG D e e' ty ay by' cy dy ∨ ZS D r ty ay by' cy dy)
    (totx : ax + bx + cx + dx = D + 3 * tx) (toty : ay + by' + cy + dy = D + 3 * ty)
    (le : cx + dx ≤ tx + r) (gh : ty < tx) (gc : cy - ty < cx - tx) (gd : dy - ty < dx - tx) :
    False := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := N
  have Y : (0 ≤ cy ∧ 0 ≤ dy ∧ 0 ≤ ty ∧ (ay + by' ≤ D + ty ∨ ty + r ≤ cy + dy)) ∨
      LG D e e' ty ay by' cy dy := by
    rcases y with (y | y) | y | y
    · obtain ⟨k0, a0, b0, c0, d0, s, I⟩ := y
      refine Or.inl ⟨c0, d0, k0, ?_⟩
      rcases I with I | ⟨ks, I | I | I | I⟩
      · exact Or.inl I.2.2.1
      · exact Or.inl (by obtain ⟨-, -, q⟩ := I; exact q)
      · obtain ⟨g0, g1, g2⟩ := I
        exact Or.inl (by linarith [ks])
      · exact Or.inr I.2.2.2
      · obtain ⟨g0, g1, g2, -, g4⟩ := I
        exact Or.inl (by linarith)
    · obtain ⟨k0, ks, g0, g2, ge, ea, eb, ed⟩ := y
      exact Or.inl ⟨g0, by linarith, k0, Or.inl (by linarith)⟩
    · exact Or.inr y
    · obtain ⟨z1, -, -, -, z5, z6, z7⟩ := y
      exact Or.inl ⟨z5, z6, z1, Or.inl z7.le⟩
  rcases x with x | ⟨mx, ja, jb, jc, jd, I, t1, t2, t3, t4, t5⟩
  swap
  · rcases Y with ⟨c0, d0, u0, yy⟩ | ⟨my, ka, kb, kc, kd, J, u1, u2, u3, u4, u5⟩
    · rcases I with I | I | I | I | I | I <;> (repeat' obtain ⟨_, I⟩ := I) <;>
        rcases yy with yy | yy <;> linarith
    · rcases I with I | I | I | I | I | I <;> rcases J with J | J | J | J | J | J <;>
        (repeat' obtain ⟨_, I⟩ := I) <;> (repeat' obtain ⟨_, J⟩ := J) <;> linarith
  rcases x with x | x
  · obtain ⟨k0, a0, b0, c0, d0, s, I⟩ := x
    rcases I with ⟨i1, i2, i3, i4, i5⟩ | ⟨ks, I | I | I | I⟩
    · rcases max_choice (0:ℝ) (bx - (D - e)) with p | p <;>
        rcases max_choice (0:ℝ) (ax - (D - e')) with q | q <;>
        rw [p] at i4 <;> rw [q] at i5 <;>
        (have := le_max_left (0:ℝ) (bx - (D - e))
         have := le_max_left (0:ℝ) (ax - (D - e'))
         have := le_max_right (0:ℝ) (bx - (D - e))
         have := le_max_right (0:ℝ) (ax - (D - e'))
         rcases Y with ⟨y1, y2, y3, yy⟩ | ⟨my, ka, kb, kc, kd, J, u1, u2, u3, u4, u5⟩
         · rcases yy with yy | yy <;> linarith
         · rcases J with J | J | J | J | J | J <;> (repeat' obtain ⟨_, J⟩ := J) <;> linarith)
    all_goals
      repeat' obtain ⟨_, I⟩ := I
      rcases Y with ⟨y1, y2, y3, yy⟩ | ⟨my, ka, kb, kc, kd, J, u1, u2, u3, u4, u5⟩
      · rcases yy with yy | yy <;> linarith
      · rcases J with J | J | J | J | J | J <;> (repeat' obtain ⟨_, J⟩ := J) <;> linarith
  · obtain ⟨k0, ks, g0, g2, ge, ea, eb, ed⟩ := x
    rcases Y with ⟨y1, y2, y3, yy⟩ | ⟨my, ka, kb, kc, kd, J, u1, u2, u3, u4, u5⟩
    · rcases yy with yy | yy <;> linarith
    · rcases J with J | J | J | J | J | J <;> (repeat' obtain ⟨_, J⟩ := J) <;> linarith

theorem lower_hab {D e e' m ja jb jc jd : ℝ} (e'0 : 0 < e') (e'e : e' ≤ e) (eD : e ≤ D)
    (sg : D < e + e') (I : PG.InG D e e' m ja jb jc jd) : ja + jb ≤ D + m := by
  rcases I with I | I | I | I | I | I <;> (repeat' obtain ⟨_, I⟩ := I) <;> linarith

/-- **Own-piece stability of the four-cycle with `sigma > 0`**: bad triples (`hcd` included) and
pairs, `Z` included. -/
theorem ownFourG (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d) :
    OwnStable v h (Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have gh : y h < x h := by
    refine gt h ?_
    rcases hS with bad | ⟨-, j, -, rfl⟩
    · rw [bads, Finset.mem_filter] at bad
      have := bad.1
      simp only [tri, Finset.mem_filter] at this
      exact this.2
    · simp
  by_cases e : S = {h, c, d}
  · rw [e, sum3 x h c d (by simp [hc, hd, cd])] at le
    rw [e] at gt
    have gc := gt c (by simp)
    have gd := gt d (by simp)
    have F := factsG H T
    have f3 := F.f3
    have D := F.dD
    have Eab : v {h, a, b} = v {h, a} + v {h, b} - lv v h + Ex v h {h, a, b} := by
      unfold Ex; rw [X_triple h a b (by simp [ha, hb, ab])]; ring
    have Ecd : v {h, c, d} = v {h, c} + v {h, d} - lv v h + Ex v h {h, c, d} := by
      unfold Ex; rw [X_triple h c d (by simp [hc, hd, cd])]; ring
    have N : Nm4 (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d}) :=
      ⟨T.bbd, T.le2, T.le1, T.sig, T.bcd, T.lecd⟩
    have imp : ∀ u ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d,
        u ∈ VNM.imputations v := by
      rintro u ((q | q) | q) <;> exact q.1
    have xi : x ∈ VNM.imputations v := by
      rcases hx with q | q
      · exact q.1
      · exact imp x q
    have Cx := coOf H n xi f3 D
    have Cy := coOf H n (imp y hy) f3 D
    have upper : ∀ u ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d,
        ∀ t al be ga de, Co v h a b c d u t al be ga de →
        U4 (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
          t al be ga de ∨
        LG (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) t al be ga de := by
      rintro u hu t al be ga de C
      obtain ⟨xh, xa, xb, xc, xd, -⟩ := C
      rcases hu with q | q
      · obtain ⟨-, k, al', be', ga', de', I, f1, f2, f3', f4, f5⟩ := q
        have tk : t = k := by linarith
        have A : al = al' := by linarith
        have B : be = be' := by linarith
        have Cc : ga = ga' := by linarith
        have Dd : de = de' := by linarith
        subst tk A B Cc Dd
        exact Or.inl I
      · obtain ⟨-, m, ja, jb, jc, jd, mg, I, f1, f2, f3', f4, f5⟩ := q
        exact Or.inr ⟨m, ja, jb, jc, jd, I, by linarith, by linarith, by linarith,
          by linarith, by linarith⟩
    have yr : U4 (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
          (y h - lv v h) (y h + y a - v {h, a}) (y h + y b - v {h, b}) (y h + y c - v {h, c})
          (y h + y d - v {h, d}) ∨
        LG (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (y h - lv v h)
          (y h + y a - v {h, a}) (y h + y b - v {h, b}) (y h + y c - v {h, c})
          (y h + y d - v {h, d}) ∨
        ZS (Ex v h {h, a, b}) (Ex v h {h, c, d}) (y h - lv v h) (y h + y a - v {h, a})
          (y h + y b - v {h, b}) (y h + y c - v {h, c}) (y h + y d - v {h, d}) := by
      rcases hy with q | q
      · rcases upper y q _ _ _ _ _ Cy with r | r
        · exact Or.inl r
        · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (atZ n q Cy Eab))
    have lec : (x h + x c - v {h, c}) + (x h + x d - v {h, d}) ≤
        (x h - lv v h) + Ex v h {h, c, d} := by linarith
    have short : (y h + y c - v {h, c}) + (y h + y d - v {h, d}) <
        (y h - lv v h) + Ex v h {h, c, d} := by linarith
    have yab : (y h + y a - v {h, a}) + (y h + y b - v {h, b}) ≤
          Ex v h {h, a, b} + (y h - lv v h) ∨
        (y h - lv v h) + Ex v h {h, c, d} ≤
          (y h + y c - v {h, c}) + (y h + y d - v {h, d}) := by
      rcases yr with q | ⟨m, ja, jb, jc, jd, I, t1, t2, t3, -⟩ | q
      · rcases q with q | q
        · obtain ⟨-, -, -, -, -, s, I⟩ := q
          rcases I with I | ⟨ks, I | I | I | I⟩
          · exact Or.inl I.2.2.1
          · exact Or.inl (by obtain ⟨-, -, w⟩ := I; exact w)
          · obtain ⟨g0, g1, g2⟩ := I
            exact Or.inl (by linarith [ks])
          · exact Or.inr I.2.2.2
          · obtain ⟨g0, g1, g2, -, g4⟩ := I
            exact Or.inl (by linarith [T.le1])
        · obtain ⟨-, -, -, -, -, ea, eb, -⟩ := q
          exact Or.inl (by linarith)
      · have := lower_hab T.bbd T.le2 T.le1 T.sig I
        exact Or.inl (by linarith)
      · exact Or.inl q.2.2.2.2.2.2.le
    have hold : v {h, a, b} ≤ x h + x a + x b → False := fun q =>
      hcd_hold Cx.tot Cy.tot (r := Ex v h {h, c, d}) (by linarith) yab lec
        (by linarith) (by linarith) (by linarith)
    have piece : x ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d → False := fun q =>
      pieces4 N (upper x q _ _ _ _ _ Cx) yr Cx.tot Cy.tot lec (by linarith) (by linarith)
        (by linarith)
    rcases hx with q | q | q
    · have := q.2 {h, a, b}
      rw [sum3 x h a b (by simp [ha, hb, ab])] at this
      exact hold this
    · exact piece q
    · exact hold q.2.2.2.2.2.2.2.1.ge
  have le' : ∑ i ∈ S, x i ≤ cut v h c d S := (cut_ne (v := v) e).symm ▸ le
  rcases hy with yP | yZ
  swap
  · have held : v S ≤ ∑ i ∈ S, y i := by
      obtain ⟨-, -, -, pa, pb, pc, pd, Tab, Tac, -, -, Tbd⟩ := yZ
      rcases hS with bad | ⟨-, j, jh, rfl⟩
      · rw [bads, Finset.mem_filter] at bad
        rcases T.only S bad.1 bad.2 with r | r | r | r
        · rw [r, sum3 y h a b (by simp [ha, hb, ab])]; exact Tab.ge
        · rw [r, sum3 y h a c (by simp [ha, hc, ac])]; exact Tac
        · rw [r, sum3 y h b d (by simp [hb, hd, bd])]; exact Tbd
        · exact absurd r e
      · rw [Finset.sum_pair jh.symm]
        have q : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
        simp only [Finset.mem_insert, Finset.mem_singleton] at q
        rcases q with q | q | q | q | q
        · exact absurd q jh
        all_goals rw [q]; assumption
    have ne : S.Nonempty := by
      refine ⟨h, ?_⟩
      rcases hS with bad | ⟨-, j, -, rfl⟩
      · rw [bads, Finset.mem_filter] at bad
        have := bad.1
        simp only [tri, Finset.mem_filter] at this
        exact this.2
      · simp
    have := Finset.sum_lt_sum_of_nonempty ne gt
    linarith
  have H' := cut_game H T
  have T' := cut_bad H T
  have sub : Upp4 v h a b c d ∪ PG.Low v h a b c d ⊆
      PG.Upp (cut v h c d) h a b c d ∪ PG.Low (cut v h c d) h a b c d := by
    rw [cut_Low H T]
    exact Set.union_subset_union_left _ (upp4_sub H T)
  refine ownPG_hi H' T' x ?_ y (sub yP) S ?_ le' gt
  · rcases hx with q | q | q
    · refine Or.inl (core_hi ⟨(cut_imp (v := v) T).symm ▸ q.1, fun U => ?_⟩)
      exact le_trans (cut_le T U) (q.2 U)
    · exact Or.inr (sub q)
    · refine Or.inl (zk_hi H n (cut_imp T) (fun j hj => cut_pair n hj) (fun U q => cut_ne q) ?_ q)
      have z := cut_ex_cd H T
      unfold Ex at z
      rw [X_triple h c d (by simp [hc, hd, cd]), cut_pair n hc, cut_pair n hd, cut_lv H T] at z
      linarith
  · rcases hS with bad | pr
    · refine Or.inl ?_
      rw [bads, Finset.mem_filter] at bad ⊢
      exact ⟨bad.1, (cut_ex H T e).symm ▸ bad.2⟩
    · refine Or.inr ?_
      rwa [cut_lv H T]

end FG

end VNM.Tops

#print axioms VNM.Tops.TL.ownTail
#print axioms VNM.Tops.FL.ownFourP
#print axioms VNM.Tops.FG.ownFourG
