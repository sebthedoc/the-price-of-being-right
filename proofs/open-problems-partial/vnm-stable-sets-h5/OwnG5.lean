import TypeG5

/-!
# Own-piece stability of type P with `sigma > 0`, faces `G1` to `G4` included

A point of the core, of the upper pieces (`U`, `G1`, `G2`, `G3` cut by `x(hcd) >= v(hcd)`, `G4`) or
of the lower pieces (`P1`, `P2`, `P4`, tail, `T1'`, `Sigma`) is written as `x_h = l - m`,
`x_j = w_j - l + j'`.  The target is a point of the upper or lower pieces of the same player `h`,
and the dominator a point of the core, of the upper or of the lower pieces.  Here `r = E_hcd <= 0`
(it follows from `BadG`), so the piece `Z` (`sigma <= k <= r`) is empty.

Coalitions covered (`ownPG`, `ownPG_four`):
* the three bad triples `hab`, `hac`, `hbd` of `h`;
* the pairs `hj`, for a target with `y_h < l`;
* all five four-sets (the four that contain `h`, and `abcd`).

Left to other lemmas: the good triples through `h`, the pairs and triples without `h`, the cuts
between two players, and the pieces of other players.  A core point as target needs nothing.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace OG

/-- A core point in the coordinates of `h` (only the constraints used). -/
def Core (D e e' r m a b c d : ℝ) : Prop :=
  m ≤ 0 ∧ a + b + c + d = D + m ∧ m ≤ a ∧ m ≤ b ∧ m ≤ c ∧ m ≤ d ∧ D + m ≤ a + b ∧
    e + m ≤ a + c ∧ e' + m ≤ b + d ∧ r + m ≤ c + d

/-- The upper pieces: `m = -k`, `al = a - m`, `be = b - m`, `ga = c - m`, `de = d - m`. -/
def Up (D e e' r m a b c d : ℝ) : Prop :=
  m ≤ 0 ∧ 0 ≤ a - m ∧ 0 ≤ b - m ∧ 0 ≤ c - m ∧ 0 ≤ d - m ∧ a + b + c + d = D + m ∧
  ((e + e' - D ≤ -m ∧ -m ≤ e ∧ (a - m) + (b - m) ≤ D - m ∧
      ((c - m = 0 ∧ b - m ≤ D - e) ∨ (c - m = b - m - (D - e) ∧ D - e ≤ b - m)) ∧
      ((d - m = 0 ∧ a - m ≤ D - e') ∨ (d - m = a - m - (D - e') ∧ D - e' ≤ a - m))) ∨
   (-m ≤ e + e' - D ∧
      -- G1
      ((d - m = 0 ∧ c - m = b - m - (D - e) ∧ (a - m) + (b - m) ≤ D - m) ∨
      -- G2
      (c - m = 0 ∧ d - m = a - m - (D - e') ∧ e - m ≤ a - m) ∨
      -- G3
      ((a - m) + (c - m) = e - m ∧ (b - m) + (d - m) = D - e - 2 * m ∧
        D - m ≤ (a - m) + (b - m) ∧ -m + r ≤ (c - m) + (d - m)) ∨
      -- G4
      (a - m = e - m ∧ c - m = 0 ∧ (b - m) + (d - m) = D - e - 2 * m ∧
        D - e - (e + e' - D) - m ≤ b - m ∧ b - m ≤ D - e))))

set_option maxHeartbeats 20000000 in
/-- The upper pieces against each other, the core included. -/
theorem uu {D e e' r m a b c d k ta tb tc td : ℝ} (P : PG.Par D e e') (r0 : r ≤ 0)
    (x : Core D e e' r m a b c d ∨ Up D e e' r m a b c d) (y : Up D e e' r k ta tb tc td)
    (lt : m < k)
    (t : (ta < a ∧ tb < b ∧ a + b ≤ D + m) ∨ (ta < a ∧ tc < c ∧ a + c ≤ e + m) ∨
      (tb < b ∧ td < d ∧ b + d ≤ e' + m) ∨
      (ta < a ∧ tb < b ∧ tc < c) ∨ (ta < a ∧ tb < b ∧ td < d) ∨ (ta < a ∧ tc < c ∧ td < d) ∨
      (tb < b ∧ tc < c ∧ td < d)) : False := by
  obtain ⟨e0, le, leD, sig⟩ := P
  obtain ⟨k0, _, _, _, _, ysum, y⟩ := y
  rcases y with ⟨_, _, _, ⟨_, _⟩ | ⟨_, _⟩, ⟨_, _⟩ | ⟨_, _⟩⟩ |
      ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩⟩ <;>
    rcases x with ⟨_, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ⟨_, _, _, ⟨_, _⟩ | ⟨_, _⟩, ⟨_, _⟩ | ⟨_, _⟩⟩ |
        ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩⟩⟩ <;>
    rcases t with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ <;>
    linarith

set_option maxHeartbeats 20000000 in
/-- The core and the upper pieces against the lower pieces. -/
theorem ul {D e e' r m a b c d k ta tb tc td : ℝ} (P : PG.Par D e e') (r0 : r ≤ 0)
    (x : Core D e e' r m a b c d ∨ Up D e e' r m a b c d) (y : PG.InG D e e' k ta tb tc td)
    (lt : m < k)
    (t : (ta < a ∧ tb < b ∧ a + b ≤ D + m) ∨ (ta < a ∧ tc < c ∧ a + c ≤ e + m) ∨
      (tb < b ∧ td < d ∧ b + d ≤ e' + m) ∨
      (0 < k ∧ ta < a ∧ a ≤ m) ∨ (0 < k ∧ tb < b ∧ b ≤ m) ∨ (0 < k ∧ tc < c ∧ c ≤ m) ∨
      (0 < k ∧ td < d ∧ d ≤ m) ∨
      (ta < a ∧ tb < b ∧ tc < c) ∨ (ta < a ∧ tb < b ∧ td < d) ∨ (ta < a ∧ tc < c ∧ td < d) ∨
      (tb < b ∧ tc < c ∧ td < d)) : False := by
  have s := PG.InG.sum P y
  obtain ⟨e0, le, leD, sig⟩ := P
  obtain ⟨_, s0, s1, s2, s3, s4⟩ := s
  rcases y with ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _⟩ <;>
    rcases x with ⟨_, _, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ⟨_, _, _, ⟨_, _⟩ | ⟨_, _⟩, ⟨_, _⟩ | ⟨_, _⟩⟩ |
        ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩⟩⟩ <;>
    rcases t with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    linarith

set_option maxHeartbeats 20000000 in
/-- The lower pieces (at a depth `m < 0`) against the upper pieces. -/
theorem lu {D e e' r m a b c d k ta tb tc td : ℝ} (P : PG.Par D e e') (r0 : r ≤ 0)
    (x : PG.InG D e e' m a b c d) (y : Up D e e' r k ta tb tc td) (lt : m < k)
    (t : (ta < a ∧ tb < b ∧ a + b ≤ D + m) ∨ (ta < a ∧ tc < c ∧ a + c ≤ e + m) ∨
      (tb < b ∧ td < d ∧ b + d ≤ e' + m) ∨
      (ta < a ∧ tb < b ∧ tc < c) ∨ (ta < a ∧ tb < b ∧ td < d) ∨ (ta < a ∧ tc < c ∧ td < d) ∨
      (tb < b ∧ tc < c ∧ td < d)) : False := by
  have s := PG.InG.sum P x
  obtain ⟨e0, le, leD, sig⟩ := P
  obtain ⟨_, s0, s1, s2, s3, s4⟩ := s
  obtain ⟨k0, _, _, _, _, ysum, y⟩ := y
  rcases x with ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _⟩ <;>
    rcases y with ⟨_, _, _, ⟨_, _⟩ | ⟨_, _⟩, ⟨_, _⟩ | ⟨_, _⟩⟩ |
      ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩⟩ <;>
    rcases t with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ <;>
    linarith

set_option maxHeartbeats 20000000 in
/-- The lower pieces against each other. -/
theorem ll {D e e' m a b c d k ta tb tc td : ℝ} (P : PG.Par D e e')
    (x : PG.InG D e e' m a b c d) (y : PG.InG D e e' k ta tb tc td) (lt : m < k)
    (t : (ta < a ∧ tb < b ∧ a + b ≤ D + m) ∨ (ta < a ∧ tc < c ∧ a + c ≤ e + m) ∨
      (tb < b ∧ td < d ∧ b + d ≤ e' + m) ∨
      (0 < k ∧ ta < a ∧ a ≤ m) ∨ (0 < k ∧ tb < b ∧ b ≤ m) ∨ (0 < k ∧ tc < c ∧ c ≤ m) ∨
      (0 < k ∧ td < d ∧ d ≤ m) ∨
      (ta < a ∧ tb < b ∧ tc < c) ∨ (ta < a ∧ tb < b ∧ td < d) ∨ (ta < a ∧ tc < c ∧ td < d) ∨
      (tb < b ∧ tc < c ∧ td < d)) : False := by
  obtain ⟨e0, le, leD, sig⟩ := P
  rcases x with ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _⟩ | ⟨_, _ | _ | _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _⟩ <;>
    rcases y with ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _⟩ | ⟨_, _ | _ | _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _⟩ <;>
    rcases t with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    linarith

/-- The coalitions, in coordinates; `k` is the depth of the target. -/
def Coal (D e e' m a b c d k ta tb tc td : ℝ) : Prop :=
  (ta < a ∧ tb < b ∧ a + b ≤ D + m) ∨ (ta < a ∧ tc < c ∧ a + c ≤ e + m) ∨
  (tb < b ∧ td < d ∧ b + d ≤ e' + m) ∨
  (0 < k ∧ ta < a ∧ a ≤ m) ∨ (0 < k ∧ tb < b ∧ b ≤ m) ∨ (0 < k ∧ tc < c ∧ c ≤ m) ∨
  (0 < k ∧ td < d ∧ d ≤ m) ∨
  (ta < a ∧ tb < b ∧ tc < c) ∨ (ta < a ∧ tb < b ∧ td < d) ∨ (ta < a ∧ tc < c ∧ td < d) ∨
  (tb < b ∧ tc < c ∧ td < d)

theorem all {D e e' r m a b c d k ta tb tc td : ℝ} (P : PG.Par D e e') (r0 : r ≤ 0)
    (x : Core D e e' r m a b c d ∨ Up D e e' r m a b c d ∨ PG.InG D e e' m a b c d)
    (y : Up D e e' r k ta tb tc td ∨ PG.InG D e e' k ta tb tc td) (lt : m < k)
    (t : Coal D e e' m a b c d k ta tb tc td) : False := by
  unfold Coal at t
  rcases y with y | y
  · have k0 : k ≤ 0 := y.1
    have t' : (ta < a ∧ tb < b ∧ a + b ≤ D + m) ∨ (ta < a ∧ tc < c ∧ a + c ≤ e + m) ∨
        (tb < b ∧ td < d ∧ b + d ≤ e' + m) ∨
        (ta < a ∧ tb < b ∧ tc < c) ∨ (ta < a ∧ tb < b ∧ td < d) ∨
        (ta < a ∧ tc < c ∧ td < d) ∨ (tb < b ∧ tc < c ∧ td < d) := by
      rcases t with t | t | t | ⟨p, -⟩ | ⟨p, -⟩ | ⟨p, -⟩ | ⟨p, -⟩ | t | t | t | t
      · exact Or.inl t
      · exact Or.inr (Or.inl t)
      · exact Or.inr (Or.inr (Or.inl t))
      · linarith
      · linarith
      · linarith
      · linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inl t)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl t))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl t)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr t)))))
    rcases x with x | x | x
    · exact uu P r0 (Or.inl x) y lt t'
    · exact uu P r0 (Or.inr x) y lt t'
    · exact lu P r0 x y lt t'
  · rcases x with x | x | x
    · exact ul P r0 (Or.inl x) y lt t
    · exact ul P r0 (Or.inr x) y lt t
    · exact ll P x y lt t

/-! ## The points of the game -/

/-- The coordinates of a point. -/
def At (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) (u : Fin 5 → ℝ) (m ja jb jc jd : ℝ) : Prop :=
  u h = lv v h - m ∧ u a = v {h, a} - lv v h + ja ∧ u b = v {h, b} - lv v h + jb ∧
    u c = v {h, c} - lv v h + jc ∧ u d = v {h, d} - lv v h + jd

theorem rle {h a b c d : Fin 5} (T : PG.BadG v h a b c d) : Ex v h {h, c, d} ≤ 0 := by
  have n := T.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  by_contra q
  have n6 : [h, c, d].Nodup := by simp [hc, hd, cd]
  rcases T.only _ (tri_mem h c d n6) (not_le.1 q) with r | r | r
  · have : c ∈ ({h, a, b} : Finset (Fin 5)) := r ▸ by simp
    simp [Ne.symm hc, Ne.symm ac, Ne.symm bc] at this
  · have : d ∈ ({h, a, c} : Finset (Fin 5)) := r ▸ by simp
    simp [Ne.symm hd, Ne.symm ad, Ne.symm cd] at this
  · have : c ∈ ({h, b, d} : Finset (Fin 5)) := r ▸ by simp
    simp [Ne.symm hc, Ne.symm bc, cd] at this

theorem atCore (H : Game v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) {u : Fin 5 → ℝ}
    (hu : u ∈ VNM.core v) : ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      Core (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
        m ja jb jc jd := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := PG.facts H T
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
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have t1 := hu.2 {h, a, b}
  have t2 := hu.2 {h, a, c}
  have t3 := hu.2 {h, b, d}
  have t4 := hu.2 {h, c, d}
  rw [sum3 u h a b nab] at t1
  rw [sum3 u h a c nac] at t2
  rw [sum3 u h b d nbd] at t3
  rw [sum3 u h c d ncd] at t4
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

theorem atU {h a b c d : Fin 5} {u : Fin 5 → ℝ} (hu : u ∈ PG.Upp v h a b c d) :
    ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      Up (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
        m ja jb jc jd := by
  obtain ⟨-, k, al, be, ga, de, I, f1, f2, f3, f4, f5⟩ := hu
  obtain ⟨k0, al0, be0, ga0, de0, tot, way⟩ := I
  refine ⟨-k, al - k, be - k, ga - k, de - k,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, ?_⟩
  rcases way with ⟨s, ke, top, eg, ed⟩ | ⟨ks, g⟩
  · refine Or.inl ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
    · rcases max_cases 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨m1, m2⟩ | ⟨m1, m2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rcases max_cases 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨m1, m2⟩ | ⟨m1, m2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  · refine Or.inr ⟨by linarith, ?_⟩
    rcases g with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4, g5⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith⟩))

theorem atL {h a b c d : Fin 5} {u : Fin 5 → ℝ} (hu : u ∈ PG.Low v h a b c d) :
    ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      PG.InG (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd := by
  obtain ⟨-, m, ja, jb, jc, jd, -, I, f1, f2, f3, f4, f5⟩ := hu
  exact ⟨m, ja, jb, jc, jd, ⟨f1, f2, f3, f4, f5⟩, I⟩

theorem atPt (H : Game v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) {u : Fin 5 → ℝ}
    (hu : u ∈ VNM.core v ∪ (PG.Upp v h a b c d ∪ PG.Low v h a b c d)) :
    ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      (Core (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
          m ja jb jc jd ∨
        Up (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
          m ja jb jc jd ∨
        PG.InG (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd) := by
  rcases hu with q | q | q
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atCore H T q
    exact ⟨m, ja, jb, jc, jd, A, Or.inl k⟩
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atU q
    exact ⟨m, ja, jb, jc, jd, A, Or.inr (Or.inl k)⟩
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atL q
    exact ⟨m, ja, jb, jc, jd, A, Or.inr (Or.inr k)⟩

theorem atK {h a b c d : Fin 5} {u : Fin 5 → ℝ}
    (hu : u ∈ PG.Upp v h a b c d ∪ PG.Low v h a b c d) :
    ∃ m ja jb jc jd : ℝ, At v h a b c d u m ja jb jc jd ∧
      (Up (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
          m ja jb jc jd ∨
        PG.InG (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd) := by
  rcases hu with q | q
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atU q
    exact ⟨m, ja, jb, jc, jd, A, Or.inl k⟩
  · obtain ⟨m, ja, jb, jc, jd, A, k⟩ := atL q
    exact ⟨m, ja, jb, jc, jd, A, Or.inr k⟩

end OG

/-- Own-piece stability of type P with `sigma > 0`: bad triples and pairs. -/
theorem ownPG (H : Game v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) :
    OwnStable v h (PG.Upp v h a b c d ∪ PG.Low v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := PG.facts H T
  obtain ⟨m, xa, xb, xc, xd, ⟨x1, x2, x3, x4, x5⟩, X⟩ := OG.atPt H T hx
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

/-- Own-piece stability of type P with `sigma > 0`: the four-sets. -/
theorem ownPG_four (H : Game v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) :
    ∀ x ∈ VNM.core v ∪ (PG.Upp v h a b c d ∪ PG.Low v h a b c d),
      ∀ y ∈ PG.Upp v h a b c d ∪ PG.Low v h a b c d, ∀ S : Finset (Fin 5), S.card = 4 →
        ∑ i ∈ S, x i ≤ v S → ¬ ∀ i ∈ S, y i < x i := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have F := PG.facts H T
  obtain ⟨m, xa, xb, xc, xd, ⟨x1, x2, x3, x4, x5⟩, X⟩ := OG.atPt H T hx
  obtain ⟨k, ya, yb, yc, yd, ⟨y1, y2, y3, y4, y5⟩, Y⟩ := OG.atK hy
  have vS := (H.four S hS).2
  -- the level of the target
  have yh : y h ≤ 1/4 := by
    have lg : -(Ex v h {h, a, c}) ≤ k := by
      have := T.le1
      have := T.le2
      rcases Y with Y | Y
      · obtain ⟨-, -, -, -, -, -, w⟩ := Y
        rcases w with ⟨-, w, -⟩ | ⟨w, -⟩ <;> linarith
      · have := (PG.InG.sum (PG.par T) Y).2.1
        linarith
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
    have three : (ya < xa ∧ yb < xb ∧ yc < xc) ∨ (ya < xa ∧ yb < xb ∧ yd < xd) ∨
        (ya < xa ∧ yc < xc ∧ yd < xd) ∨ (yb < xb ∧ yc < xc ∧ yd < xd) := by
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
    refine OG.all (PG.par T) (OG.rle T) X Y (by linarith) ?_
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr three))))))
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

#print axioms VNM.Tops.ownPG
#print axioms VNM.Tops.ownPG_four
