import TypeN5

/-!
# Own-piece stability of types N and D (THEOREM-H5 draft 6, [82.3] to [82.5])

Every point of the core, of `W` and of the lower pieces is written as
`x_h = l - B`, `x_d = w_d - l + U`, `x_c = w_c - l + sp`, `x_b = w_b - l + sq + dq`,
`x_a = w_a - l + sr + dr`.  A bad triple of `h` can then be used by `x` only if the two
`s` of its partners add up to at most `E + B`.

* `upW`: core and `W` do not dominate `W` ([82.3]).
* `upD`, `upN`: core and `W` do not dominate the lower pieces ([82.4]).
* `freeD`, `freeN`: the lower pieces do not dominate each other ([82.5]).
* `ownD`, `ownN`: `OwnStable` for `W` with the lower pieces.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace ND

/-- The three sheets of `W`, with `B = -k`. -/
def Sheet (E B sp sq sr : ℝ) : Prop :=
  sp + sq + sr = E ∧ ((sq = sr ∧ -B ≤ sq ∧ sp ≤ -B) ∨ (sp = sr ∧ -B ≤ sp ∧ sq ≤ -B) ∨
    (sp = sq ∧ -B ≤ sp ∧ sr ≤ -B))

/-- A point of the core or of `W`. -/
def Up (E dq dr B sp sq sr : ℝ) : Prop :=
  B ≤ 0 ∧ ((sp + sq + sr ≤ E ∧ E + B ≤ sp + sq ∧ E + B ≤ sq + sr ∧ E + B ≤ sp + sr ∧
    B ≤ sp ∧ B ≤ sq + dq ∧ B ≤ sr + dr) ∨ Sheet E B sp sq sr)

/-- `x` can use a bad triple of `h` against `y`. -/
def Tri (E B sp sq sr yp yq yr : ℝ) : Prop :=
  (yp < sp ∧ yq < sq ∧ sp + sq ≤ E + B) ∨ (yq < sq ∧ yr < sr ∧ sq + sr ≤ E + B) ∨
  (yp < sp ∧ yr < sr ∧ sp + sr ≤ E + B)

/-- `x` can use a bad triple or a pair `hj` with a partner `j` against `y`. -/
def Coal (E dq dr B sp sq sr yp yq yr : ℝ) : Prop :=
  Tri E B sp sq sr yp yq yr ∨ (yp < sp ∧ sp ≤ B) ∨ (yq < sq ∧ sq + dq ≤ B) ∨
  (yr < sr ∧ sr + dr ≤ B)

theorem upW {E dq dr B sp sq sr C yp yq yr : ℝ} (q0 : 0 ≤ dq) (qr : dq ≤ dr)
    (x : Up E dq dr B sp sq sr) (y : Sheet E C yp yq yr) (lt : B < C) (C0 : C ≤ 0)
    (t : Tri E B sp sq sr yp yq yr) : False := by
  obtain ⟨B0, x⟩ := x
  obtain ⟨ys, y⟩ := y
  rcases x with ⟨_, _, _, _, _, _, _⟩ | ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ <;>
    rcases y with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases t with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith

set_option maxHeartbeats 4000000 in
/-- [82.4] for type D. -/
theorem upD {c dq dr B sp sq sr m yp yq yr : ℝ} (c0 : 0 ≤ c) (q0 : 0 ≤ dq) (qr : dq ≤ dr)
    (x : Up (2 * c) dq dr B sp sq sr) (y : D3.InD c dq dr m yp yq yr) (lt : B < m)
    (t : Tri (2 * c) B sp sq sr yp yq yr) : False := by
  obtain ⟨B0, x⟩ := x
  obtain ⟨m0, y⟩ := y
  rcases x with ⟨_, _, _, _, _, _, _⟩ | ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ <;>
    rcases y with ⟨_, _, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _⟩ <;>
    rcases t with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith

set_option maxHeartbeats 20000000 in
/-- [82.5] for type D. -/
theorem freeD {c dq dr b tp tq tr : ℝ} (c0 : 0 ≤ c) (q0 : 0 ≤ dq) (qr : dq ≤ dr)
    (y : D3.InD c dq dr b tp tq tr) : D3.Free c dq dr b tp tq tr := by
  obtain ⟨b0, y⟩ := y
  constructor
  all_goals
    intro m sp sq sr x
    obtain ⟨m0, x⟩ := x
    intros
    rcases x with ⟨_, _, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _⟩ <;>
      rcases y with ⟨_, _, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _⟩ <;>
      linarith

set_option maxHeartbeats 4000000 in
/-- [82.4] for type N. -/
theorem upN {E dq dr al be HH B sp sq sr m yp yq yr : ℝ} (P : N3.Par E dq dr al be HH)
    (x : Up E dq dr B sp sq sr) (y : N3.InN E dq dr al be HH m yp yq yr) (lt : B < m)
    (t : Tri E B sp sq sr yp yq yr) : False := by
  obtain ⟨E0, q0, qr, s0, a3, b3, h3⟩ := P
  obtain ⟨B0, x⟩ := x
  obtain ⟨m0, y⟩ := y
  rcases x with ⟨_, _, _, _, _, _, _⟩ | ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ <;>
    rcases y with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
    rcases t with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith

set_option maxHeartbeats 20000000 in
/-- [82.5] for type N. -/
theorem freeN {E dq dr al be HH b tp tq tr : ℝ} (P : N3.Par E dq dr al be HH)
    (y : N3.InN E dq dr al be HH b tp tq tr) : N3.Free E dq dr al be HH b tp tq tr := by
  obtain ⟨E0, q0, qr, s0, a3, b3, h3⟩ := P
  obtain ⟨b0, y⟩ := y
  constructor
  all_goals
    intro m sp sq sr x
    obtain ⟨m0, x⟩ := x
    intros
    rcases x with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
      rcases y with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
      linarith

/-! ## The points of the game -/

/-- The coordinates of a point. -/
def At (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) (u : Fin 5 → ℝ) (B U sp sq sr : ℝ) : Prop :=
  u h = lv v h - B ∧ u d = v {h, d} - lv v h + U ∧ u c = v {h, c} - lv v h + sp ∧
    u b = v {h, b} - lv v h + (sq + (Ex v h {h, a, b} - Ex v h {h, a, c})) ∧
    u a = v {h, a} - lv v h + (sr + (Ex v h {h, a, b} - Ex v h {h, b, c}))

theorem atW {h a b c d : Fin 5} {u : Fin 5 → ℝ} (hu : u ∈ W3.W v h a b c d) :
    ∃ B sp sq sr : ℝ, B ≤ 0 ∧ At v h a b c d u B B sp sq sr ∧
      Sheet (W3.EE v h a b c) B sp sq sr := by
  obtain ⟨-, k, s, k0, -, ⟨t, mu, eq, mu0, st⟩, tot, e1, e2, e3⟩ := hu
  have a0 := (e3 0).2
  have b1 := (e3 1).2
  have c2 := (e3 2).2
  simp only [W3.P, W3.ex, W3.De, Matrix.cons_val] at a0 b1 c2
  refine ⟨-k, k + s 2, k + s 1, k + s 0, by linarith, ⟨by linarith, by linarith, by linarith,
    by linarith, by linarith⟩, by linarith, ?_⟩
  fin_cases t
  · have h1 : s 1 = mu := eq 1 (by decide)
    have h2 : s 2 = mu := eq 2 (by decide)
    have st : s 0 ≤ 0 := st
    exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)
  · have h1 : s 0 = mu := eq 0 (by decide)
    have h2 : s 2 = mu := eq 2 (by decide)
    have st : s 1 ≤ 0 := st
    exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  · have h1 : s 0 = mu := eq 0 (by decide)
    have h2 : s 1 = mu := eq 1 (by decide)
    have st : s 2 ≤ 0 := st
    exact Or.inl ⟨by linarith, by linarith, by linarith⟩

theorem atCore (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) {u : Fin 5 → ℝ}
    (hu : u ∈ VNM.core v) :
    ∃ B U sp sq sr : ℝ, At v h a b c d u B U sp sq sr ∧ B ≤ U ∧
      Up (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
        (Ex v h {h, a, b} - Ex v h {h, b, c}) B sp sq sr := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := W3.facts H T
  have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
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
  have nbc : [h, b, c].Nodup := by simp [hb, hc, bc]
  have t1 := hu.2 {h, a, b}
  have t2 := hu.2 {h, a, c}
  have t3 := hu.2 {h, b, c}
  rw [sum3 u h a b nab] at t1
  rw [sum3 u h a c nac] at t2
  rw [sum3 u h b c nbc] at t3
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebc := F.Ebc
  refine ⟨lv v h - u h, u d - v {h, d} + lv v h, u c - v {h, c} + lv v h,
    u b - v {h, b} + lv v h - (Ex v h {h, a, b} - Ex v h {h, a, c}),
    u a - v {h, a} + lv v h - (Ex v h {h, a, b} - Ex v h {h, b, c}),
    ⟨by ring, by ring, by ring, by ring, by ring⟩, by linarith, by linarith,
    Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩⟩

/-- What a dominating coalition says in coordinates. -/
theorem coal (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) {x y : Fin 5 → ℝ}
    {B U sp sq sr C V yp yq yr : ℝ} (X : At v h a b c d x B U sp sq sr)
    (Y : At v h a b c d y C V yp yq yr) (S : Finset (Fin 5))
    (hS : S ∈ bads v h ∨ (y h < lv v h ∧ ∃ j, j ≠ h ∧ S = {h, j}))
    (le : ∑ i ∈ S, x i ≤ v S) (gt : ∀ i ∈ S, y i < x i) :
    B < C ∧ (Tri (W3.EE v h a b c) B sp sq sr yp yq yr ∨
      (0 < C ∧ (Coal (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
        (Ex v h {h, a, b} - Ex v h {h, b, c}) B sp sq sr yp yq yr ∨ (V < U ∧ U ≤ B)))) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := W3.facts H T
  have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  obtain ⟨x1, x2, x3, x4, x5⟩ := X
  obtain ⟨y1, y2, y3, y4, y5⟩ := Y
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebc := F.Ebc
  have gh : y h < x h := by
    refine gt h ?_
    rcases hS with bad | ⟨-, j, -, rfl⟩
    · rw [bads, Finset.mem_filter] at bad
      rcases T.only S bad.1 bad.2 with r | r | r <;> rw [r] <;> simp
    · simp
  refine ⟨by linarith, ?_⟩
  rcases hS with bad | ⟨yl, j, jh, rfl⟩
  · refine Or.inl ?_
    rw [bads, Finset.mem_filter] at bad
    rcases T.only S bad.1 bad.2 with rfl | rfl | rfl
    · rw [sum3 x h a b (by simp [ha, hb, ab])] at le
      have g1 := gt a (by simp)
      have g2 := gt b (by simp)
      exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · rw [sum3 x h a c (by simp [ha, hc, ac])] at le
      have g1 := gt a (by simp)
      have g2 := gt c (by simp)
      exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    · rw [sum3 x h b c (by simp [hb, hc, bc])] at le
      have g1 := gt b (by simp)
      have g2 := gt c (by simp)
      exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  · refine Or.inr ⟨by linarith, ?_⟩
    rw [Finset.sum_pair jh.symm] at le
    have g1 := gt j (by simp)
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl jh
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
    · exact Or.inl (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- [82.3] to [82.5] for any family of lower pieces with the three properties. -/
theorem own_gen (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (In : ℝ → ℝ → ℝ → ℝ → Prop) (Low : Set (Fin 5 → ℝ))
    (low : ∀ u ∈ Low, ∃ m sp sq sr, In m sp sq sr ∧ At v h a b c d u m 0 sp sq sr)
    (pos : ∀ m sp sq sr, In m sp sq sr → 0 ≤ m ∧ 0 ≤ sp ∧
      0 ≤ sq + (Ex v h {h, a, b} - Ex v h {h, a, c}) ∧
      0 ≤ sr + (Ex v h {h, a, b} - Ex v h {h, b, c}))
    (up : ∀ B sp sq sr m yp yq yr,
      Up (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
        (Ex v h {h, a, b} - Ex v h {h, b, c}) B sp sq sr → In m yp yq yr → B < m →
      Tri (W3.EE v h a b c) B sp sq sr yp yq yr → False)
    (ll : ∀ m sp sq sr k yp yq yr, In m sp sq sr → In k yp yq yr → m < k →
      Coal (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
        (Ex v h {h, a, b} - Ex v h {h, b, c}) m sp sq sr yp yq yr → False) :
    OwnStable v h (W3.W v h a b c d ∪ Low) := by
  intro x hx y hy S hS le gt
  have q0 : 0 ≤ Ex v h {h, a, b} - Ex v h {h, a, c} := by linarith [T.le1]
  have qr : Ex v h {h, a, b} - Ex v h {h, a, c} ≤ Ex v h {h, a, b} - Ex v h {h, b, c} := by
    linarith [T.le2]
  -- a point of the core or of `W`
  have upper : x ∈ VNM.core v ∨ x ∈ W3.W v h a b c d →
      ∃ B U sp sq sr, At v h a b c d x B U sp sq sr ∧ (U ≤ B → U ≤ 0) ∧
        Up (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
          (Ex v h {h, a, b} - Ex v h {h, b, c}) B sp sq sr := by
    rintro (q | q)
    · obtain ⟨B, U, sp, sq, sr, A, -, u⟩ := atCore H T q
      exact ⟨B, U, sp, sq, sr, A, fun k => k.trans u.1, u⟩
    · obtain ⟨B, sp, sq, sr, B0, A, s⟩ := atW q
      exact ⟨B, B, sp, sq, sr, A, fun _ => B0, B0, Or.inr s⟩
  have X : (∃ B U sp sq sr, At v h a b c d x B U sp sq sr ∧ (U ≤ B → U ≤ 0) ∧
        Up (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
          (Ex v h {h, a, b} - Ex v h {h, b, c}) B sp sq sr) ∨
      (∃ m sp sq sr, In m sp sq sr ∧ At v h a b c d x m 0 sp sq sr) := by
    rcases hx with q | q | q
    · obtain ⟨B, U, sp, sq, sr, A, u0, u⟩ := upper (Or.inl q)
      exact Or.inl ⟨B, U, sp, sq, sr, A, u0, u⟩
    · obtain ⟨B, U, sp, sq, sr, A, u0, u⟩ := upper (Or.inr q)
      exact Or.inl ⟨B, U, sp, sq, sr, A, u0, u⟩
    · exact Or.inr (low x q)
  rcases hy with yW | yL
  · obtain ⟨C, yp, yq, yr, C0, Ay, ys⟩ := atW yW
    rcases X with ⟨B, U, sp, sq, sr, Ax, -, u⟩ | ⟨m, sp, sq, sr, I, Ax⟩
    · obtain ⟨lt, t | ⟨c, -⟩⟩ := coal H T Ax Ay S hS le gt
      · exact upW q0 qr u ys lt C0 t
      · linarith
    · obtain ⟨lt, -⟩ := coal H T Ax Ay S hS le gt
      linarith [(pos _ _ _ _ I).1]
  · obtain ⟨k, yp, yq, yr, J, Ay⟩ := low y yL
    have P := pos _ _ _ _ J
    rcases X with ⟨B, U, sp, sq, sr, Ax, u0, u⟩ | ⟨m, sp, sq, sr, I, Ax⟩
    · obtain ⟨lt, t | ⟨-, t | ⟨p1, p2⟩⟩⟩ := coal H T Ax Ay S hS le gt
      · exact up _ _ _ _ _ _ _ _ u J lt t
      · have B0 := u.1
        rcases t with t | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
        · exact up _ _ _ _ _ _ _ _ u J lt t
        all_goals linarith [P.2.1, P.2.2.1, P.2.2.2]
      · linarith [u0 p2]
    · obtain ⟨lt, t | ⟨-, t | ⟨p1, p2⟩⟩⟩ := coal H T Ax Ay S hS le gt
      · exact ll _ _ _ _ _ _ _ _ I J lt (Or.inl t)
      · exact ll _ _ _ _ _ _ _ _ I J lt t
      · linarith

end ND

/-- Own-piece stability of type D. -/
theorem ownD (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : 0 ≤ W3.EE v h a b c) :
    OwnStable v h (W3.W v h a b c d ∪ D3.Low v h a b c d) := by
  have c0 : 0 ≤ W3.EE v h a b c / 2 := by linarith
  have q0 : 0 ≤ Ex v h {h, a, b} - Ex v h {h, a, c} := by linarith [T.le1]
  have qr : Ex v h {h, a, b} - Ex v h {h, a, c} ≤ Ex v h {h, a, b} - Ex v h {h, b, c} := by
    linarith [T.le2]
  have two : W3.EE v h a b c = 2 * (W3.EE v h a b c / 2) := by ring
  refine ND.own_gen H T (D3.InD (W3.EE v h a b c / 2) (Ex v h {h, a, b} - Ex v h {h, a, c})
    (Ex v h {h, a, b} - Ex v h {h, b, c})) _ ?_ ?_ ?_ ?_
  · rintro u ⟨-, m, sp, sq, sr, -, I, f1, f5, f4, f3, f2⟩
    exact ⟨m, sp, sq, sr, I, f1, by rw [f5, add_zero], f4, f3, f2⟩
  · intro m sp sq sr I
    have := I.sum c0 q0 qr
    exact ⟨I.1, this.2⟩
  · intro B sp sq sr m yp yq yr x y lt t
    rw [two] at x t
    exact ND.upD c0 q0 qr x y lt t
  · intro m sp sq sr k yp yq yr I J lt t
    have F := ND.freeD c0 q0 qr J
    have tot := (I.sum c0 q0 qr).1
    rcases t with (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · exact F.pq _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.qr _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.pr _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.hp _ _ _ _ I lt ‹_› ‹_›
    · exact F.hq _ _ _ _ I lt ‹_› ‹_›
    · exact F.hr _ _ _ _ I lt ‹_› ‹_›

/-- Own-piece stability of type N. -/
theorem ownN (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : W3.EE v h a b c < 0) :
    OwnStable v h (W3.W v h a b c d ∪ N3.Low v h a b c d) := by
  have P : N3.Par (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
      (Ex v h {h, a, b} - Ex v h {h, b, c}) (Ex v h {h, b, c} / 3) (Ex v h {h, a, c} / 3)
      ((2 * Ex v h {h, a, b} - Ex v h {h, a, c} / 3) / 3) := by
    have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    have := T.bbc
    have := T.le1
    have := T.le2
    constructor <;> linarith
  refine ND.own_gen H T (N3.InN (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
    (Ex v h {h, a, b} - Ex v h {h, b, c}) (Ex v h {h, b, c} / 3) (Ex v h {h, a, c} / 3)
    ((2 * Ex v h {h, a, b} - Ex v h {h, a, c} / 3) / 3)) _ ?_ ?_ ?_ ?_
  · rintro u ⟨-, m, sp, sq, sr, -, I, f1, f5, f4, f3, f2⟩
    exact ⟨m, sp, sq, sr, I, f1, by rw [f5, add_zero], f4, f3, f2⟩
  · intro m sp sq sr I
    have := I.sum P
    exact ⟨I.1, this.2⟩
  · intro B sp sq sr m yp yq yr x y lt t
    exact ND.upN P x y lt t
  · intro m sp sq sr k yp yq yr I J lt t
    have F := ND.freeN P J
    have tot := (I.sum P).1
    rcases t with (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · exact F.pq _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.qr _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.pr _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.hp _ _ _ _ I lt ‹_› ‹_›
    · exact F.hq _ _ _ _ I lt ‹_› ‹_›
    · exact F.hr _ _ _ _ I lt ‹_› ‹_›

#print axioms ownD
#print axioms ownN

end VNM.Tops
