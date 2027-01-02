import TypeP5

/-!
# Own-piece stability of type P with `sigma <= 0`

A point of the core, of `U` or of the lower pieces (`L_S`, `L_R`, tails, `T1'`, `Sigma`) is written
as `x_h = l - m`, `x_j = w_j - l + j'`.  The target is a point of `U` or of a lower piece of the
same player `h`, and the dominator a point of the core, of `U` or of a lower piece.

Coalitions covered (`ownP`, `ownP_four`):
* the three bad triples `hab`, `hac`, `hbd` of `h`;
* the pairs `hj`, for a target with `y_h < l`;
* all five four-sets (the four that contain `h`, and `abcd`).

Left to other lemmas: the good triples through `h`, the pairs and triples without `h`, the cuts
between two players, and the pieces of other players.  A core point as target needs nothing.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace OP

/-- A core point in the coordinates of `h` (only the constraints used). -/
def Core (D e e' m a b c d : ℝ) : Prop :=
  m ≤ 0 ∧ a + b + c + d = D + m ∧ m ≤ a ∧ m ≤ b ∧ m ≤ c ∧ m ≤ d ∧ D + m ≤ a + b ∧
    e + m ≤ a + c ∧ e' + m ≤ b + d

/-- The piece `U`: `m = -k`, `al = a - m`, and so on. -/
def Up (D e e' m a b c d : ℝ) : Prop :=
  m ≤ 0 ∧ -e ≤ m ∧ 0 ≤ a - m ∧ 0 ≤ b - m ∧ (a - m) + (b - m) ≤ D - m ∧
    c - m = max 0 (b - m - (D - e)) ∧ d - m = max 0 (a - m - (D - e')) ∧
    a + b + c + d = D + m

/-- `x` can use a bad triple of `h` against the target. -/
def Tri (D e e' m a b c d ta tb tc td : ℝ) : Prop :=
  (ta < a ∧ tb < b ∧ a + b ≤ D + m) ∨ (ta < a ∧ tc < c ∧ a + c ≤ e + m) ∨
  (tb < b ∧ td < d ∧ b + d ≤ e' + m)

/-- `x` can use a pair `hj` against the target. -/
def Pair (m a b c d ta tb tc td : ℝ) : Prop :=
  (ta < a ∧ a ≤ m) ∨ (tb < b ∧ b ≤ m) ∨ (tc < c ∧ c ≤ m) ∨ (td < d ∧ d ≤ m)

/-- Three partners are better off under `x`. -/
def Three (a b c d ta tb tc td : ℝ) : Prop :=
  (ta < a ∧ tb < b ∧ tc < c) ∨ (ta < a ∧ tb < b ∧ td < d) ∨ (ta < a ∧ tc < c ∧ td < d) ∨
  (tb < b ∧ tc < c ∧ td < d)

/-- Core, `U` or lower piece. -/
def Pt (D e e' m a b c d : ℝ) : Prop :=
  Core D e e' m a b c d ∨ Up D e e' m a b c d ∨ P3.InP D e e' m a b c d

/-- The core and `U` against `U`. -/
theorem uu {D e e' m a b c d k ta tb tc td : ℝ} (P : P3.Par D e e')
    (x : Core D e e' m a b c d ∨ Up D e e' m a b c d) (y : Up D e e' k ta tb tc td)
    (lt : m < k) (t : Tri D e e' m a b c d ta tb tc td ∨ Three a b c d ta tb tc td) : False := by
  obtain ⟨e0, le, sig⟩ := P
  obtain ⟨k0, ke, ya, yb, ytop, yc, yd, ysum⟩ := y
  rcases max_cases 0 (tb - k - (D - e)) with ⟨f1, g1⟩ | ⟨f1, g1⟩ <;> rw [f1] at yc <;>
    rcases max_cases 0 (ta - k - (D - e')) with ⟨f2, g2⟩ | ⟨f2, g2⟩ <;> rw [f2] at yd <;>
    (rcases x with ⟨_, _, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, xc, xd, _⟩
     rotate_left
     rcases max_cases 0 (b - m - (D - e)) with ⟨f3, g3⟩ | ⟨f3, g3⟩ <;> rw [f3] at xc <;>
       rcases max_cases 0 (a - m - (D - e')) with ⟨f4, g4⟩ | ⟨f4, g4⟩ <;> rw [f4] at xd) <;>
    rcases t with (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) |
      (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
    linarith

set_option maxHeartbeats 8000000 in
/-- The core and `U` against the lower pieces. -/
theorem ul {D e e' m a b c d k ta tb tc td : ℝ} (P : P3.Par D e e')
    (x : Core D e e' m a b c d ∨ Up D e e' m a b c d) (y : P3.InP D e e' k ta tb tc td)
    (lt : m < k)
    (t : Tri D e e' m a b c d ta tb tc td ∨ Pair m a b c d ta tb tc td ∨
      Three a b c d ta tb tc td) : False := by
  have s := P3.InP.sum P y
  obtain ⟨e0, le, sig⟩ := P
  obtain ⟨k0, y⟩ := y
  obtain ⟨_, s1, s2, s3, s4⟩ := s
  have m0 : m ≤ 0 := by rcases x with x | x <;> exact x.1
  rcases t with t | p | t
  rotate_left
  · rcases p with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  all_goals
    rcases y with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;>
      (rcases x with ⟨_, _, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, xc, xd, _⟩
       rotate_left
       rcases max_cases 0 (b - m - (D - e)) with ⟨f3, g3⟩ | ⟨f3, g3⟩ <;> rw [f3] at xc <;>
         rcases max_cases 0 (a - m - (D - e')) with ⟨f4, g4⟩ | ⟨f4, g4⟩ <;> rw [f4] at xd)
  all_goals
    first
    | (rcases t with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith)
    | (rcases t with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith)

set_option maxHeartbeats 20000000 in
/-- The lower pieces against each other. -/
theorem ll {D e e' m a b c d k ta tb tc td : ℝ} (P : P3.Par D e e')
    (x : P3.InP D e e' m a b c d) (y : P3.InP D e e' k ta tb tc td) (lt : m < k)
    (t : Tri D e e' m a b c d ta tb tc td ∨ Pair m a b c d ta tb tc td ∨
      Three a b c d ta tb tc td) : False := by
  obtain ⟨e0, le, sig⟩ := P
  obtain ⟨k0, y⟩ := y
  obtain ⟨m0, x⟩ := x
  rcases x with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;>
    rcases y with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;>
    rcases t with (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) |
      (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) |
      (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
    linarith

theorem all {D e e' m a b c d k ta tb tc td : ℝ} (P : P3.Par D e e')
    (x : Pt D e e' m a b c d) (y : Up D e e' k ta tb tc td ∨ P3.InP D e e' k ta tb tc td)
    (lt : m < k)
    (t : Tri D e e' m a b c d ta tb tc td ∨ (0 < k ∧ Pair m a b c d ta tb tc td) ∨
      Three a b c d ta tb tc td) : False := by
  have t' : Tri D e e' m a b c d ta tb tc td ∨ Pair m a b c d ta tb tc td ∨
      Three a b c d ta tb tc td := t.imp_right (Or.imp_left And.right)
  rcases y with y | y
  · have k0 : k ≤ 0 := y.1
    have u : Core D e e' m a b c d ∨ Up D e e' m a b c d := by
      rcases x with x | x | x
      · exact Or.inl x
      · exact Or.inr x
      · exact absurd x.1 (by linarith)
    refine uu P u y lt ?_
    rcases t with t | ⟨p, -⟩ | t
    · exact Or.inl t
    · linarith
    · exact Or.inr t
  · rcases x with x | x | x
    · exact ul P (Or.inl x) y lt t'
    · exact ul P (Or.inr x) y lt t'
    · exact ll P x y lt t'

/-! ## The points of the game -/

/-- The coordinates of a point. -/
def At (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) (u : Fin 5 → ℝ) (m ja jb jc jd : ℝ) : Prop :=
  u h = lv v h - m ∧ u a = v {h, a} - lv v h + ja ∧ u b = v {h, b} - lv v h + jb ∧
    u c = v {h, c} - lv v h + jc ∧ u d = v {h, d} - lv v h + jd

theorem atCore (H : Game v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) {u : Fin 5 → ℝ}
    (hu : u ∈ VNM.core v) : ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      Core (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := P3.facts H T
  have tot : u h + u a + u b + u c + u d = 1 := by rw [← sum5 u n, hu.1.1, H.univ]
  have gh := core_level H hu h
  have pr : ∀ j, h ≠ j → v {h, j} ≤ u h + u j := fun j hj => by
    have := hu.2 {h, j}; rwa [Finset.sum_pair hj] at this
  have pa := pr a ha
  have pb := pr b hb
  have pc := pr c hc
  have pd := pr d hd
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
  have t1 := hu.2 {h, a, b}
  have t2 := hu.2 {h, a, c}
  have t3 := hu.2 {h, b, d}
  rw [sum3 u h a b nab] at t1
  rw [sum3 u h a c nac] at t2
  rw [sum3 u h b d nbd] at t3
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebd := F.Ebd
  refine ⟨lv v h - u h, u a - v {h, a} + lv v h, u b - v {h, b} + lv v h,
    u c - v {h, c} + lv v h, u d - v {h, d} + lv v h,
    ⟨by ring, by ring, by ring, by ring, by ring⟩, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem atU {h a b c d : Fin 5} {u : Fin 5 → ℝ} (hu : u ∈ P3.U v h a b c d) :
    ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      Up (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd := by
  obtain ⟨-, k, al, be, k0, ke, al0, be0, top, tot, f1, f2, f3, f4, f5⟩ := hu
  refine ⟨-k, al - k, be - k,
    max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) - k,
    max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) - k,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, by linarith⟩
  · ring_nf
  · ring_nf

theorem atL {h a b c d : Fin 5} {u : Fin 5 → ℝ} (hu : u ∈ P3.Low v h a b c d) :
    ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧ m ≤ lv v h ∧
      P3.InP (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd := by
  obtain ⟨-, m, ja, jb, jc, jd, mg, I, f1, f2, f3, f4, f5⟩ := hu
  exact ⟨m, ja, jb, jc, jd, ⟨f1, f2, f3, f4, f5⟩, mg, I⟩

theorem atPt (H : Game v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) {u : Fin 5 → ℝ}
    (hu : u ∈ VNM.core v ∪ (P3.U v h a b c d ∪ P3.Low v h a b c d)) :
    ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      Pt (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd := by
  rcases hu with q | q | q
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atCore H T q
    exact ⟨m, ja, jb, jc, jd, A, Or.inl k⟩
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atU q
    exact ⟨m, ja, jb, jc, jd, A, Or.inr (Or.inl k)⟩
  · obtain ⟨m, ja, jb, jc, jd, A, -, k⟩ := atL q
    exact ⟨m, ja, jb, jc, jd, A, Or.inr (Or.inr k)⟩

theorem atK {h a b c d : Fin 5} {u : Fin 5 → ℝ}
    (hu : u ∈ P3.U v h a b c d ∪ P3.Low v h a b c d) :
    ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      (Up (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd ∨
        P3.InP (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd) := by
  rcases hu with q | q
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atU q
    exact ⟨m, ja, jb, jc, jd, A, Or.inl k⟩
  · obtain ⟨m, ja, jb, jc, jd, A, -, k⟩ := atL q
    exact ⟨m, ja, jb, jc, jd, A, Or.inr k⟩

end OP

/-- Own-piece stability of type P with `sigma <= 0`: bad triples and pairs. -/
theorem ownP (H : Game v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) :
    OwnStable v h (P3.U v h a b c d ∪ P3.Low v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := P3.facts H T
  obtain ⟨m, xa, xb, xc, xd, ⟨x1, x2, x3, x4, x5⟩, X⟩ := OP.atPt H T hx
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

/-- Own-piece stability of type P with `sigma <= 0`: the four-sets. -/
theorem ownP_four (H : Game v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) :
    ∀ x ∈ VNM.core v ∪ (P3.U v h a b c d ∪ P3.Low v h a b c d),
      ∀ y ∈ P3.U v h a b c d ∪ P3.Low v h a b c d, ∀ S : Finset (Fin 5), S.card = 4 →
        ∑ i ∈ S, x i ≤ v S → ¬ ∀ i ∈ S, y i < x i := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have F := P3.facts H T
  obtain ⟨m, xa, xb, xc, xd, ⟨x1, x2, x3, x4, x5⟩, X⟩ := OP.atPt H T hx
  obtain ⟨k, ya, yb, yc, yd, ⟨y1, y2, y3, y4, y5⟩, Y⟩ := OP.atK hy
  have vS := (H.four S hS).2
  -- the level of the target
  have yh : y h ≤ 1/4 := by
    have lg : -(Ex v h {h, a, c}) ≤ k := by
      rcases Y with Y | Y
      · exact Y.2.1
      · linarith [Y.1, T.bac]
    linarith [T.le1, F.g1, F.s2]
  have yi : y ∈ VNM.imputations v := by
    rcases hy with q | q <;> exact q.1
  have xi : x ∈ VNM.imputations v := by
    rcases hx with q | q | q
    · exact q.1
    · exact q.1
    · exact q.1
  by_cases hm : h ∈ S
  · have gh := gt h hm
    -- three partners lie in `S`
    have three : OP.Three xa xb xc xd ya yb yc yd := by
      have e : ∃ j, j ∉ S := by
        by_contra q
        push Not at q
        have : S = Finset.univ := Finset.eq_univ_iff_forall.2 q
        rw [this] at hS
        simp at hS
      obtain ⟨j, hj⟩ := e
      have mem : ∀ i, i ≠ j → i ∈ S := by
        intro i ij
        have : S = Finset.univ.erase j := by
          refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
          · exact Finset.mem_erase.2 ⟨fun q => hj (q ▸ ht), Finset.mem_univ _⟩
          · simp [hS]
        rw [this]
        exact Finset.mem_erase.2 ⟨ij, Finset.mem_univ _⟩
      have n0 := n
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at n0
      obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
      have ga : a ≠ j → ya < xa := fun q => by have := gt a (mem a q); linarith
      have gb : b ≠ j → yb < xb := fun q => by have := gt b (mem b q); linarith
      have gc : c ≠ j → yc < xc := fun q => by have := gt c (mem c q); linarith
      have gd : d ≠ j → yd < xd := fun q => by have := gt d (mem d q); linarith
      have q : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
      simp only [Finset.mem_insert, Finset.mem_singleton] at q
      rcases q with rfl | rfl | rfl | rfl | rfl
      · exact absurd hm hj
      · exact Or.inr (Or.inr (Or.inr ⟨gb (Ne.symm ab), gc (Ne.symm ac), gd (Ne.symm ad)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨ga ab, gc (Ne.symm bc), gd (Ne.symm bd)⟩))
      · exact Or.inr (Or.inl ⟨ga ac, gb bc, gd (Ne.symm cd)⟩)
      · exact Or.inl ⟨ga ad, gb bd, gc cd⟩
    exact OP.all (P3.par T) X Y (by linarith) (Or.inr (Or.inr three))
  · -- `S` is the complement of `h`
    have e : S = Finset.univ.erase h := by
      refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
      · exact Finset.mem_erase.2 ⟨fun q => hm (q ▸ ht), Finset.mem_univ _⟩
      · simp [hS]
    have sy : ∑ i ∈ S, y i + y h = 1 := by
      rw [e, Finset.sum_erase_add _ _ (Finset.mem_univ h), yi.1, H.univ]
    have lt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := by
      refine Finset.sum_lt_sum_of_nonempty ?_ gt
      exact Finset.card_pos.1 (by omega)
    linarith

end VNM.Tops

#print axioms VNM.Tops.ownP
#print axioms VNM.Tops.ownP_four
