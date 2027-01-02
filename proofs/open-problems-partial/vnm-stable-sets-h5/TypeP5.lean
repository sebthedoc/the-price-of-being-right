import OwnND5

/-!
# Type P with `sigma <= 0`: the external side (THEOREM-H5 draft 6, [22], [90], [93])

The bad triples of `h` are `hab` (excess `D`, the largest), `hac` (excess `e`) and `hbd`
(excess `e' <= e`), with `e + e' <= D`.  Below the level `l`: `x_h = l - m`,
`x_j = w_j - l + j'`, and `a' + b' + c' + d' = D + m`.

* `InP`: the lower pieces `L_S`, `L_R`, the tail (`e' < e`), `T1'` and `Sigma` (`e' = e`).
* `core_L`: (L) as a statement about real numbers only ([90.3], [93.1]).
* `props_P`: the upper piece `U` with the lower pieces has (L), (B1), (B2), (B3).
* `witnessTypeP`: external stability for a game in which the player `0` has type P.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace P3

/-- The lower pieces: depth `m` and `(a', b', c', d')`. -/
def InP (D e e' m a b c d : ℝ) : Prop :=
  0 ≤ m ∧
  -- L_S
  ((m ≤ e / 3 ∧ a = 2 * D - e - 2 * b ∧ c = b - (D - e) ∧ d = m ∧ D - e + m ≤ b ∧
    b ≤ D - (e + m) / 2) ∨
  -- L_R
  (m ≤ e' / 3 ∧ b = 2 * D - e' - 2 * a ∧ c = m ∧ d = a - (D - e') ∧ D - e' + m ≤ a ∧
    a ≤ D - (e' + m) / 2) ∨
  -- tail 1, T1
  (e / 3 ≤ m ∧ m ≤ D - 2 * e / 3 ∧ a = e / 3 ∧ b = D - 2 * e / 3 ∧ c = e / 3 ∧ d = m) ∨
  -- tail 2
  (e' < e ∧ D - 2 * e / 3 ≤ m ∧ a = e / 3 ∧ b = m ∧ c = e / 3 ∧ d = D - 2 * e / 3) ∨
  -- T1'
  (e' = e ∧ e / 3 ≤ m ∧ m ≤ D - 2 * e / 3 ∧ a = D - 2 * e / 3 ∧ b = e / 3 ∧ c = e / 3 ∧ d = m) ∨
  -- Sigma
  (e' = e ∧ 2 * D - 5 * e / 3 ≤ m ∧ a = D - 2 * e / 3 ∧ b = D - 2 * e / 3 ∧
    c = m - (2 * D - 5 * e / 3) + e / 3 ∧ d = D - 2 * e / 3))

/-- The part of the curve `C` that lies in `U` only. -/
def Mid (D e e' m a b c d : ℝ) : Prop :=
  m = 0 ∧ a = D - b ∧ c = 0 ∧ d = 0 ∧ e' ≤ b ∧ b ≤ D - e

/-- The constants of type P with `sigma <= 0`. -/
structure Par (D e e' : ℝ) : Prop where
  e'0 : 0 < e'
  le : e' ≤ e
  sig : e + e' ≤ D

theorem InP.sum {D e e' m a b c d : ℝ} (P : Par D e e') (h : InP D e e' m a b c d) :
    a + b + c + d = D + m ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d := by
  obtain ⟨e0, le, sig⟩ := P
  obtain ⟨m0, h⟩ := h
  rcases h with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩
  all_goals
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- No point of the pieces or of `C` of depth below `m` dominates the target. -/
structure Free (D e e' m ta tb tc td : ℝ) : Prop where
  T : ∀ k a b c d, InP D e e' k a b c d ∨ Mid D e e' k a b c d → k < m → ta < a → tb < b →
    a + b ≤ k + D → False
  S : ∀ k a b c d, InP D e e' k a b c d → k < m → ta < a → tc < c → a + c ≤ k + e → False
  R : ∀ k a b c d, InP D e e' k a b c d → k < m → tb < b → td < d → b + d ≤ k + e' → False
  pa : ∀ k a b c d, InP D e e' k a b c d → k < m → ta < a → a ≤ k → False
  pb : ∀ k a b c d, InP D e e' k a b c d → k < m → tb < b → b ≤ k → False
  pc : ∀ k a b c d, InP D e e' k a b c d → k < m → tc < c → c ≤ k → False
  pd : ∀ k a b c d, InP D e e' k a b c d → k < m → td < d → d ≤ k → False

/-- (L) for type P with `sigma <= 0`: a target below the level that no piece of smaller depth
dominates is a piece. -/
theorem core_L {D e e' m ta tb tc td : ℝ} (P : Par D e e') (m0 : 0 < m)
    (tot : ta + tb + tc + td = D + m) (F : Free D e e' m ta tb tc td) :
    InP D e e' m ta tb tc td := by
  have P' := P
  obtain ⟨e'0, le, sig⟩ := P'
  have e0 : 0 < e := by linarith
  -- the points of `L_S`, `L_R`, the tails
  have lS : ∀ k b : ℝ, 0 ≤ k → k ≤ e / 3 → D - e + k ≤ b → b ≤ D - (e + k) / 2 →
      InP D e e' k (2 * D - e - 2 * b) b (b - (D - e)) k := fun k b k0 k1 b1 b2 =>
    ⟨k0, Or.inl ⟨k1, rfl, rfl, rfl, b1, b2⟩⟩
  have lR : ∀ k a : ℝ, 0 ≤ k → k ≤ e' / 3 → D - e' + k ≤ a → a ≤ D - (e' + k) / 2 →
      InP D e e' k a (2 * D - e' - 2 * a) k (a - (D - e')) := fun k a k0 k1 a1 a2 =>
    ⟨k0, Or.inr (Or.inl ⟨k1, rfl, rfl, rfl, a1, a2⟩)⟩
  have t1 : ∀ k : ℝ, e / 3 ≤ k → k ≤ D - 2 * e / 3 →
      InP D e e' k (e / 3) (D - 2 * e / 3) (e / 3) k := fun k k1 k2 =>
    ⟨by linarith, Or.inr (Or.inr (Or.inl ⟨k1, k2, rfl, rfl, rfl, rfl⟩))⟩
  rcases le_or_gt m (D - 2 * e / 3) with mq | mq
  swap
  · -- `m > q`
    rcases lt_or_eq_of_le le with lt | eq
    · have t2 : ∀ k : ℝ, D - 2 * e / 3 ≤ k →
          InP D e e' k (e / 3) k (e / 3) (D - 2 * e / 3) := fun k k1 =>
        ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inl ⟨lt, k1, rfl, rfl, rfl, rfl⟩)))⟩
      have hd : D - 2 * e / 3 ≤ td := not_lt.1 fun n =>
        F.pd _ _ _ _ _ (t2 _ le_rfl) mq n le_rfl
      have ha : e / 3 ≤ ta := not_lt.1 fun n =>
        F.pa _ _ _ _ _ (t2 _ le_rfl) mq n (by linarith)
      have hc : e / 3 ≤ tc := not_lt.1 fun n =>
        F.pc _ _ _ _ _ (t2 _ le_rfl) mq n (by linarith)
      have hb : m ≤ tb := by
        by_contra n
        obtain ⟨k, k1, k2⟩ := exists_between (max_lt (not_le.1 n) mq)
        have u1 := (le_max_left _ _).trans_lt k1
        have u2 := (le_max_right _ _).trans_lt k1
        exact F.pb _ _ _ _ _ (t2 k u2.le) k2 u1 le_rfl
      refine ⟨m0.le, Or.inr (Or.inr (Or.inr (Or.inl ⟨lt, mq.le, by linarith, by linarith,
        by linarith, by linarith⟩)))⟩
    · have T1' : InP D e e' (D - 2 * e / 3) (D - 2 * e / 3) (e / 3) (e / 3) (D - 2 * e / 3) :=
        ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨eq, by linarith, le_rfl, rfl, rfl, rfl, rfl⟩))))⟩
      have T1 := t1 (D - 2 * e / 3) (by linarith) le_rfl
      have hd : D - 2 * e / 3 ≤ td := not_lt.1 fun n => F.pd _ _ _ _ _ T1 mq n le_rfl
      have hb : D - 2 * e / 3 ≤ tb := not_lt.1 fun n => F.pb _ _ _ _ _ T1 mq n le_rfl
      have ha : D - 2 * e / 3 ≤ ta := not_lt.1 fun n => F.pa _ _ _ _ _ T1' mq n le_rfl
      have hc : e / 3 ≤ tc := by
        by_contra n
        obtain ⟨k, k1, k2⟩ := exists_between (max_lt (not_le.1 n) (show (0:ℝ) < e / 3 by linarith))
        have u1 := (le_max_left _ _).trans_lt k1
        have u2 := (le_max_right _ _).trans_lt k1
        have R := lR k (D - (e' + k) / 2) u2.le (by linarith) (by linarith) le_rfl
        exact F.pc _ _ _ _ _ R (by linarith) u1 le_rfl
      have mb : 2 * D - 5 * e / 3 ≤ m := by linarith
      have sg : ∀ k : ℝ, 2 * D - 5 * e / 3 ≤ k → InP D e e' k (D - 2 * e / 3) (D - 2 * e / 3)
          (k - (2 * D - 5 * e / 3) + e / 3) (D - 2 * e / 3) := fun k k1 =>
        ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨eq, k1, rfl, rfl, rfl, rfl⟩))))⟩
      have hc2 : m - (2 * D - 5 * e / 3) + e / 3 ≤ tc := by
        by_contra n
        have n := not_le.1 n
        obtain ⟨k, k1, k2⟩ := exists_between (max_lt (show 2 * D - 5 * e / 3 < m by linarith)
          (show tc + (2 * D - 5 * e / 3) - e / 3 < m by linarith))
        have u1 := (le_max_left _ _).trans_lt k1
        have u2 := (le_max_right _ _).trans_lt k1
        exact F.pc _ _ _ _ _ (sg k u1.le) k2 (by linarith) (by linarith)
      refine ⟨m0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨eq, mb, by linarith, by linarith,
        by linarith, by linarith⟩))))⟩
  -- `m <= q`: the pairs
  have hd : m ≤ td := by
    by_contra n
    obtain ⟨k, k1, k2⟩ := exists_between (max_lt (not_le.1 n) m0)
    have u1 := (le_max_left _ _).trans_lt k1
    have u2 := (le_max_right _ _).trans_lt k1
    rcases le_or_gt k (e / 3) with j | j
    · exact F.pd _ _ _ _ _ (lS k (D - e + k) u2.le j le_rfl (by linarith)) k2 u1 le_rfl
    · exact F.pd _ _ _ _ _ (t1 k j.le (by linarith)) k2 u1 le_rfl
  have ha : min m (e / 3) ≤ ta := by
    by_contra n
    obtain ⟨k, k1, k2⟩ := exists_between (max_lt (not_le.1 n)
      (lt_min m0 (show (0:ℝ) < e / 3 by linarith)))
    have u1 := (le_max_left _ _).trans_lt k1
    have u2 := (le_max_right _ _).trans_lt k1
    have v1 := k2.trans_le (min_le_left _ _)
    have v2 := k2.trans_le (min_le_right _ _)
    exact F.pa _ _ _ _ _ (lS k (D - (e + k) / 2) u2.le v2.le (by linarith) le_rfl) v1
      (by linarith) (by linarith)
  have hc : min m (e / 3) ≤ tc := by
    by_contra n
    obtain ⟨k, k1, k2⟩ := exists_between (max_lt (not_le.1 n)
      (lt_min m0 (show (0:ℝ) < e / 3 by linarith)))
    have u1 := (le_max_left _ _).trans_lt k1
    have u2 := (le_max_right _ _).trans_lt k1
    have v1 := k2.trans_le (min_le_left _ _)
    have v2 := k2.trans_le (min_le_right _ _)
    exact F.pc _ _ _ _ _ (lS k (D - e + k) u2.le v2.le le_rfl (by linarith)) v1
      (by linarith) (by linarith)
  have hb : min m (e' / 3) ≤ tb := by
    by_contra n
    obtain ⟨k, k1, k2⟩ := exists_between (max_lt (not_le.1 n)
      (lt_min m0 (show (0:ℝ) < e' / 3 by linarith)))
    have u1 := (le_max_left _ _).trans_lt k1
    have u2 := (le_max_right _ _).trans_lt k1
    have v1 := k2.trans_le (min_le_left _ _)
    have v2 := k2.trans_le (min_le_right _ _)
    exact F.pb _ _ _ _ _ (lR k (D - (e' + k) / 2) u2.le v2.le (by linarith) le_rfl) v1
      (by linarith) (by linarith)
  have p1 : 0 < min m (e / 3) := lt_min m0 (by linarith)
  have p2 : 0 < min m (e' / 3) := lt_min m0 (by linarith)
  have a0 : 0 < ta := p1.trans_le ha
  have b0 : 0 < tb := p2.trans_le hb
  have c0 : 0 < tc := p1.trans_le hc
  -- `C` through `T`, `S`, `R`
  have C_S : ∀ b : ℝ, D - e ≤ b → b ≤ D - e / 2 →
      InP D e e' 0 (2 * D - e - 2 * b) b (b - (D - e)) 0 := fun b b1 b2 =>
    lS 0 b le_rfl (by linarith) (by linarith) (by linarith)
  have C_R : ∀ a : ℝ, D - e' ≤ a → a ≤ D - e' / 2 →
      InP D e e' 0 a (2 * D - e' - 2 * a) 0 (a - (D - e')) := fun a a1 a2 =>
    lR 0 a le_rfl (by linarith) (by linarith) (by linarith)
  rcases lt_or_ge (D - e) tb with c2 | c2
  · -- `b > B`
    have ae : ta < e := by linarith
    by_cases g : ta + 2 * tc < e
    · exfalso
      obtain ⟨b, b1, b2⟩ := exists_between (show D - e + tc < D - (e + ta) / 2 by linarith)
      exact F.S _ _ _ _ _ (C_S b (by linarith) (by linarith)) m0 (by linarith) (by linarith)
        (by linarith)
    have g := not_lt.1 g
    have le2 : ta + 2 * tb ≤ 2 * D - e := by linarith
    rcases lt_or_eq_of_le le2 with st | eq
    · exfalso
      obtain ⟨b, b1, b2⟩ := exists_between (show tb < (2 * D - e - ta) / 2 by linarith)
      exact F.T _ _ _ _ _ (Or.inl (C_S b (by linarith) (by linarith))) m0 (by linarith) b1
        (by linarith)
    have dm : td = m := by linarith
    have ac : ta + 2 * tc = e := by linarith
    rcases le_or_gt m (e / 3) with j | j
    · rw [min_eq_left j] at ha hc
      exact ⟨m0.le, Or.inl ⟨j, by linarith, by linarith, dm, by linarith, by linarith⟩⟩
    · rw [min_eq_right j.le] at ha hc
      exact ⟨m0.le, Or.inr (Or.inr (Or.inl ⟨j.le, mq, by linarith, by linarith, by linarith, dm⟩))⟩
  rcases lt_or_ge (D - e') ta with c3 | c3
  · -- `a > A`
    have be : tb < e' := by linarith
    by_cases g : tb + 2 * td < e'
    · exfalso
      obtain ⟨a, a1, a2⟩ := exists_between (show D - e' + td < D - (e' + tb) / 2 by linarith)
      exact F.R _ _ _ _ _ (C_R a (by linarith) (by linarith)) m0 (by linarith) (by linarith)
        (by linarith)
    have g := not_lt.1 g
    by_cases st : 2 * ta + tb < 2 * D - e'
    · exfalso
      obtain ⟨a, a1, a2⟩ := exists_between (show ta < D - (e' + tb) / 2 by linarith)
      exact F.T _ _ _ _ _ (Or.inl (C_R a (by linarith) (by linarith))) m0 a1 (by linarith)
        (by linarith)
    have st := not_lt.1 st
    rcases le_or_gt m (e / 3) with j | j
    · rw [min_eq_left j] at ha hc
      have cm : tc = m := by linarith
      have bd : tb + 2 * td = e' := by linarith
      have bm : m ≤ tb := by
        by_contra n
        have n := not_le.1 n
        rcases le_total m (e' / 3) with k | k
        · rw [min_eq_left k] at hb; linarith
        · rw [min_eq_right k] at hb; linarith
      refine ⟨m0.le, Or.inr (Or.inl ⟨by linarith, by linarith, cm, by linarith, by linarith,
        by linarith⟩)⟩
    · rw [min_eq_right j.le] at ha hc
      rw [min_eq_right (show e' / 3 ≤ m by linarith)] at hb
      have eq : e' = e := by linarith
      refine ⟨m0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eq, j.le, mq, by linarith,
        by linarith, by linarith, by linarith⟩))))⟩
  · -- `b <= B` and `a <= A`
    exfalso
    rcases lt_or_ge tb e' with j | j
    · obtain ⟨b, b1, b2⟩ := exists_between
        (lt_min j (show tb < 2 * (D - ta) - e' by linarith))
      have u1 := b2.trans_le (min_le_left _ _)
      have u2 := b2.trans_le (min_le_right _ _)
      have q := C_R (D - (e' + b) / 2) (by linarith) (by linarith)
      exact F.T _ _ _ _ _ (Or.inl q) m0 (by linarith) (by linarith) (by linarith)
    have aD : ta < D - tb := by linarith
    rcases lt_or_eq_of_le c2 with k | k
    · obtain ⟨b, b1, b2⟩ := exists_between (lt_min (show tb < D - ta by linarith) k)
      have u1 := b2.trans_le (min_le_left _ _)
      have u2 := b2.trans_le (min_le_right _ _)
      exact F.T 0 (D - b) b 0 0 (Or.inr ⟨rfl, rfl, rfl, rfl, by linarith, u2.le⟩) m0
        (by linarith) b1 (by linarith)
    · obtain ⟨b, b1, b2⟩ := exists_between (show tb < (2 * D - e - ta) / 2 by linarith)
      exact F.T _ _ _ _ _ (Or.inl (C_S b (by linarith) (by linarith))) m0 (by linarith) b1
        (by linarith)

/-! ## The game -/

/-- `hab` (the largest), `hac`, `hbd` are the bad triples of `h`, with `e + e' <= D`. -/
structure BadP (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bab : 0 < Ex v h {h, a, b}
  bac : 0 < Ex v h {h, a, c}
  bbd : 0 < Ex v h {h, b, d}
  le1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  le2 : Ex v h {h, b, d} ≤ Ex v h {h, a, c}
  sig : Ex v h {h, a, c} + Ex v h {h, b, d} ≤ Ex v h {h, a, b}
  only : ∀ U ∈ tri h, 0 < Ex v h U → U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, b, d}

/-- The numbers used everywhere. -/
structure Facts (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  f3 : 3 * fv v h = v {h, a} + v {h, b} + v {h, c} + v {h, d} - 1
  dD : Ex v h {h, a, b} = 3 * (lv v h - fv v h)
  Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h
  Eac : Ex v h {h, a, c} = v {h, a, c} - v {h, a} - v {h, c} + lv v h
  Ebd : Ex v h {h, b, d} = v {h, b, d} - v {h, b} - v {h, d} + lv v h
  g0 : 0 ≤ lv v h
  g1 : lv v h ≤ 1/8
  s2 : Ex v h {h, a, b} ≤ lv v h - 1/100
  wa : 7/25 ≤ v {h, a}
  wb : 7/25 ≤ v {h, b}
  wc : 7/25 ≤ v {h, c}
  wd : 7/25 ≤ v {h, d}

theorem facts (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) : Facts v h a b c d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
  have n4 : [h, a, c].Nodup := by simp [ha, hc, ac]
  have n5 : [h, b, d].Nodup := by simp [hb, hd, bd]
  have mT := tri_mem h a b n3
  have w := worst_excess h _ mT (fun U hU => by
    by_cases q : 0 < Ex v h U
    · rcases T.only U hU q with r | r | r
      · rw [r]
      · rw [r]; exact T.le1
      · rw [r]; exact T.le2.trans T.le1
    · exact le_trans (not_lt.1 q) T.bab.le) T.bab
  have f := three_f (v := v) n
  have w1 := w_bounds H ha
  have w2 := w_bounds H hb
  have w3 := w_bounds H hc
  have w4 := w_bounds H hd
  have t1 := t_bounds H n3
  have Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h := by
    unfold Ex; rw [X_triple h a b n3]
  have Eac : Ex v h {h, a, c} = v {h, a, c} - v {h, a} - v {h, c} + lv v h := by
    unfold Ex; rw [X_triple h a c n4]
  have Ebd : Ex v h {h, b, d} = v {h, b, d} - v {h, b} - v {h, d} + lv v h := by
    unfold Ex; rw [X_triple h b d n5]
  have dD := w
  have g1 : lv v h ≤ 1/8 := by
    rw [Eab] at w
    linarith [w3.2, w4.2, t1.2]
  have fl : fv v h ≤ lv v h := le_max_left _ _
  have g0 : 0 ≤ lv v h := by linarith [w1.1, w2.1, w3.1, w4.1, f]
  exact
    { f3 := f, dD := dD, Eab := Eab, Eac := Eac, Ebd := Ebd, g0 := g0, g1 := g1,
      s2 := by linarith [w1.1, w2.1, t1.2], wa := w1.1, wb := w2.1, wc := w3.1, wd := w4.1 }

/-- The piece `U` of [22] (`sigma <= 0`): `x_h = l + k`, `x_j = w_j - x_h + rho_j`. -/
def U (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ ∃ k al be : ℝ, 0 ≤ k ∧ k ≤ Ex v h {h, a, c} ∧ 0 ≤ al ∧ 0 ≤ be ∧
    al + be ≤ Ex v h {h, a, b} + k ∧
    al + be + max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) +
      max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) = Ex v h {h, a, b} + 3 * k ∧
    x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
    x b = v {h, b} - (lv v h + k) + be ∧
    x c = v {h, c} - (lv v h + k) + max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) ∧
    x d = v {h, d} - (lv v h + k) + max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d}))}

/-- The lower pieces. -/
def Low (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ ∃ m ja jb jc jd : ℝ, m ≤ lv v h ∧
    InP (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd ∧
    x h = lv v h - m ∧ x a = v {h, a} - lv v h + ja ∧ x b = v {h, b} - lv v h + jb ∧
    x c = v {h, c} - lv v h + jc ∧ x d = v {h, d} - lv v h + jd}

theorem mkU (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) (k al be ga de : ℝ)
    (k0 : 0 ≤ k) (ke : k ≤ Ex v h {h, a, c}) (al0 : 0 ≤ al) (be0 : 0 ≤ be)
    (top : al + be ≤ Ex v h {h, a, b} + k)
    (eg : ga = max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})))
    (ed : de = max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})))
    (tot : al + be + ga + de = Ex v h {h, a, b} + 3 * k) :
    ∃ x ∈ U v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
      x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
      x d = v {h, d} - (lv v h + k) + de := by
  have n := T.nodup
  have F := facts H T
  have g0 : 0 ≤ ga := eg ▸ le_max_left _ _
  have d0 : 0 ≤ de := ed ▸ le_max_left _ _
  obtain ⟨f1, f2, f3, f4, f5⟩ := pt_vals n (lv v h + k) (v {h, a} - (lv v h + k) + al)
    (v {h, b} - (lv v h + k) + be) (v {h, c} - (lv v h + k) + ga)
    (v {h, d} - (lv v h + k) + de)
  have hi : lv v h + k ≤ 1/4 := by
    have := T.le1; linarith [F.g1, F.s2]
  refine ⟨_, ⟨imp_of H n _ ?_ ?_ ?_ ?_ ?_ ?_, k, al, be, k0, ke, al0, be0, top,
    by rw [← eg, ← ed]; exact tot, f1, f2, f3, by rw [f4, eg], by rw [f5, ed]⟩, f1, f2, f3, f4, f5⟩
  · rw [f1, f2, f3, f4, f5]
    have := F.f3
    have := F.dD
    linarith
  · rw [f1]; linarith [F.g0]
  · rw [f2]; linarith [F.wa]
  · rw [f3]; linarith [F.wb]
  · rw [f4]; linarith [F.wc]
  · rw [f5]; linarith [F.wd]

theorem par {h a b c d : Fin 5} (T : BadP v h a b c d) :
    Par (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) :=
  ⟨T.bbd, T.le2, T.sig⟩

theorem mkL (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) (m ja jb jc jd : ℝ)
    (mg : m ≤ lv v h)
    (I : InP (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd) :
    ∃ x ∈ Low v h a b c d, x h = lv v h - m ∧ x a = v {h, a} - lv v h + ja ∧
      x b = v {h, b} - lv v h + jb ∧ x c = v {h, c} - lv v h + jc ∧
      x d = v {h, d} - lv v h + jd := by
  have n := T.nodup
  have F := facts H T
  obtain ⟨tot, a0, b0, c0, d0⟩ := I.sum (par T)
  obtain ⟨f1, f2, f3, f4, f5⟩ := pt_vals n (lv v h - m) (v {h, a} - lv v h + ja)
    (v {h, b} - lv v h + jb) (v {h, c} - lv v h + jc) (v {h, d} - lv v h + jd)
  refine ⟨_, ⟨imp_of H n _ ?_ ?_ ?_ ?_ ?_ ?_, m, ja, jb, jc, jd, mg, I, f1, f2, f3, f4, f5⟩,
    f1, f2, f3, f4, f5⟩
  · rw [f1, f2, f3, f4, f5]
    have := F.f3
    have := F.dD
    linarith
  · rw [f1]; linarith
  · rw [f2]; linarith [F.wa, F.g1]
  · rw [f3]; linarith [F.wb, F.g1]
  · rw [f4]; linarith [F.wc, F.g1]
  · rw [f5]; linarith [F.wd, F.g1]

/-- (L): [90.3] and [93.1]. -/
theorem lower_L (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ U v h a b c d ∪ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ (U v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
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
  have no : ∀ x, x ∈ U v h a b c d ∪ Low v h a b c d → VNM.Dominates v x z → False :=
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
      InP (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) k ja jb jc jd →
      ∃ x ∈ U v h a b c d ∪ Low v h a b c d, x h = lv v h - k ∧
        x a = v {h, a} - lv v h + ja ∧ x b = v {h, b} - lv v h + jb ∧
        x c = v {h, c} - lv v h + jc ∧ x d = v {h, d} - lv v h + jd := by
    intro k ja jb jc jd km I
    obtain ⟨x, mx, r⟩ := mkL H T k ja jb jc jd (by linarith) I
    exact ⟨x, Or.inr mx, r⟩
  have pairD : ∀ (j : Fin 5) (x : Fin 5 → ℝ) (k y : ℝ), h ≠ j →
      x ∈ U v h a b c d ∪ Low v h a b c d → k < m → x h = lv v h - k →
      x j = v {h, j} - lv v h + y → y ≤ k → z j - v {h, j} + lv v h < y → False := by
    intro j x k y hj mx km f1 fj yk yz
    exact no x mx (dom_pair hj (by rw [f1, fj]; linarith) (by rw [f1]; linarith)
      (by rw [fj]; linarith))
  refine core_L P m0 total
    { T := fun k ja jb jc jd I km l1 l2 l3 => ?_, S := fun k ja jb jc jd I km l1 l2 l3 => ?_,
      R := fun k ja jb jc jd I km l1 l2 l3 => ?_, pa := fun k ja jb jc jd I km l1 l2 => ?_,
      pb := fun k ja jb jc jd I km l1 l2 => ?_, pc := fun k ja jb jc jd I km l1 l2 => ?_,
      pd := fun k ja jb jc jd I km l1 l2 => ?_ }
  · have pt' : ∃ x ∈ U v h a b c d ∪ Low v h a b c d, x h = lv v h - k ∧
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
        exact ⟨x, Or.inl mx, by rw [f1, k0]; ring, by rw [f2]; ring, by rw [f3]; ring⟩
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

/-- The threshold of `h` at the partner `j` is met. -/
theorem thr (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (h1 : Arm v h (lv v h)) (t : ℝ) (j : Fin 5) (lt : Lev v h t)
    (ta : j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ t)
    (tb : j = b ∨ j = c → lv v h + Ex v h {h, b, d} ≤ t)
    (jm : j = a ∨ j = b ∨ j = c ∨ j = d) : Thr v h j t := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have L := lv_le h _ lt
  refine ⟨lt, h1.mono L, fun U U' cU mU cU' mU' cp => ?_⟩
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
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
  have XE : ∀ W, X v h W = Ex v h W - lv v h := fun W => by unfold Ex; ring
  have symm : Couple h j U U' → Couple h j U' U := by
    rintro ⟨ne, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
    · exact ⟨ne.symm, Or.inl c'.symm⟩
    · exact ⟨ne.symm, Or.inr (Or.inl ⟨m2, m1⟩)⟩
    · exact ⟨ne.symm, Or.inr (Or.inr ⟨m2, m1⟩)⟩
  have share : ∀ x y z : Fin 5, h ≠ x → h ≠ y → h ≠ z → x ≠ y → x ≠ z → y ≠ z →
      Couple h j {h, x, y} {h, x, z} → j ≠ h → j ≠ y ∧ j ≠ z := by
    rintro x y z hx hy hz xy xz yz ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩ jh
    · have a1 : x ∈ ({h, x, y} : Finset (Fin 5)).erase h := by simp [Ne.symm hx]
      have a2 : x ∈ ({h, x, z} : Finset (Fin 5)).erase h := by simp [Ne.symm hx]
      exact absurd a2 (Finset.disjoint_left.1 c' a1)
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [e] at m2; simp [Ne.symm hy, Ne.symm xy, yz] at m2
      · rw [e] at m1; simp [Ne.symm hz, Ne.symm xz, Ne.symm yz] at m1
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · exact m1 (by rw [e]; simp)
      · exact m2 (by rw [e]; simp)
  have jh : j ≠ h := by
    rcases jm with r | r | r | r <;> rw [r]
    exacts [Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd]
  have sw : ∀ x y : Fin 5, ({h, x, y} : Finset (Fin 5)) = {h, y, x} := fun x y => by
    rw [Finset.pair_comm]
  have dD := F.dD
  have sig := T.sig
  have C1 : Couple h j {h, a, b} {h, a, c} →
      X v h {h, a, b} + X v h {h, a, c} + 3 * fv v h ≤ t := by
    intro c1
    have q := share a b c ha hb hc ab ac bc c1 jh
    have : j = a ∨ j = d := by
      rcases jm with r | r | r | r
      exacts [Or.inl r, absurd r q.1, absurd r q.2, Or.inr r]
    have := ta this
    rw [XE, XE]; linarith
  have C2 : Couple h j {h, a, b} {h, b, d} →
      X v h {h, a, b} + X v h {h, b, d} + 3 * fv v h ≤ t := by
    intro c1
    rw [sw a b] at c1
    have q := share b a d hb ha hd (Ne.symm ab) bd ad c1 jh
    have : j = b ∨ j = c := by
      rcases jm with r | r | r | r
      exacts [absurd r q.1, Or.inl r, Or.inr r, absurd r q.2]
    have := tb this
    rw [XE, XE]; linarith
  have C3 : X v h {h, a, c} + X v h {h, b, d} + 3 * fv v h ≤ t := by
    have := lv_le h _ lt
    rw [XE, XE]; linarith
  rcases T.only U (mem U cU mU) bU with r | r | r <;>
    rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r' <;> rw [r, r'] at cp symm ⊢
  · exact absurd rfl cp.1
  · exact C1 cp
  · exact C2 cp
  · rw [add_comm (X v h {h, a, c})]; exact C1 (symm cp)
  · exact absurd rfl cp.1
  · exact C3
  · rw [add_comm (X v h {h, b, d})]; exact C2 (symm cp)
  · rw [add_comm (X v h {h, b, d})]; exact C3
  · exact absurd rfl cp.1

/-- `h` is safe if `k0 + sig_a >= e` and `k0 + sig_b >= e'`. -/
theorem safe (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (h1 : Arm v h (lv v h)) (z : Fin 5 → ℝ) (l : Lev v h (z h)) (S : Finset (Fin 5))
    (Sc : S.card = 3) (hS : h ∈ S) (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q)
    (Ua : Ex v h {h, a, c} ≤ z h - lv v h + (z h + z a - v {h, a}))
    (Ub : Ex v h {h, b, d} ≤ z h - lv v h + (z h + z b - v {h, b})) : Safe v h S z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have L := lv_le h _ l
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have sig := T.sig
  have dD := F.dD
  have bmax : ∀ W ∈ tri h, Ex v h W ≤ Ex v h {h, a, b} := by
    intro W hW
    by_cases q : 0 < Ex v h W
    · rcases T.only W hW q with r | r | r <;> rw [r]
      exacts [e1, e2.trans e1]
    · exact (not_lt.1 q).trans T.bab.le
  -- two triples that are not both bad
  have good : ∀ W ∈ tri h, ∀ W' ∈ tri h, ¬ (0 < Ex v h W ∧ 0 < Ex v h W') →
      Ex v h W + Ex v h W' ≤ Ex v h {h, a, b} := by
    intro W hW W' hW' nb
    by_cases q : 0 < Ex v h W
    · have : Ex v h W' ≤ 0 := not_lt.1 fun q' => nb ⟨q, q'⟩
      linarith [bmax W hW]
    · linarith [bmax W' hW', not_lt.1 q]
  -- two bad triples of `h` without a common partner
  have apart : ∀ j k x o : Fin 5, [h, j, k, x, o].Nodup →
      Ex v h {h, j, k} + Ex v h {h, x, o} ≤ Ex v h {h, a, b} := by
    intro j k x o nn
    have nn0 := nn
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at nn0
    obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn0
    have m1 : ({h, j, k} : Finset (Fin 5)) ∈ tri h := tri_mem h j k (by simp [hj, hk, jk])
    have m2 : ({h, x, o} : Finset (Fin 5)) ∈ tri h := tri_mem h x o (by simp [hx, ho, xo])
    by_cases q : 0 < Ex v h {h, j, k} ∧ 0 < Ex v h {h, x, o}
    swap
    · exact good _ m1 _ m2 q
    have dis : ∀ w : Fin 5, h ≠ w → w ∈ ({h, j, k} : Finset (Fin 5)) →
        w ∈ ({h, x, o} : Finset (Fin 5)) → False := by
      intro w hw u1 u2
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hw, false_or] at u1 u2
      rcases u1 with rfl | rfl <;> rcases u2 with r | r
      exacts [jx r, jo r, kx r, ko r]
    rcases T.only _ m1 q.1 with r | r | r <;> rcases T.only _ m2 q.2 with r' | r' | r' <;>
      rw [r, r'] at dis ⊢
    all_goals first
      | exact sig
      | linarith
      | (refine (dis a ha ?_ ?_).elim <;> simp <;> done)
      | (refine (dis b hb ?_ ?_).elim <;> simp <;> done)
      | (refine (dis c hc ?_ ?_).elim <;> simp <;> done)
      | (refine (dis d hd ?_ ?_).elim <;> simp <;> done)
  refine safe_of_excess h1 z l S Sc hS (fun j k x o nn _ => ?_)
    (fun j k x o nn _ => ?_) (fun j k x o nn _ => ?_)
  · have := apart j k x o nn
    linarith
  swap
  · have := apart j x k o (by
      have p : [h, j, x, k, o].Perm [h, j, k, x, o] :=
        List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
      exact p.nodup_iff.2 nn)
    linarith
  · have nn0 := nn
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at nn0
    obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn0
    have m1 : ({h, j, k} : Finset (Fin 5)) ∈ tri h := tri_mem h j k (by simp [hj, hk, jk])
    have m2 : ({h, j, o} : Finset (Fin 5)) ∈ tri h := tri_mem h j o (by simp [hj, ho, jo])
    have Pj := P2 h j hj
    by_cases q : 0 < Ex v h {h, j, k} ∧ 0 < Ex v h {h, j, o}
    swap
    · have := good _ m1 _ m2 q
      linarith
    have third : ∀ w : Fin 5, h ≠ w → w ∈ ({h, j, k} : Finset (Fin 5)) →
        w ∈ ({h, j, o} : Finset (Fin 5)) → w = j := by
      intro w hw u1 u2
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hw, false_or] at u1 u2
      rcases u1 with r | r
      · exact r
      rcases u2 with r' | r'
      · exact r'
      exact absurd (r.symm.trans r') ko
    have diff : ({h, j, k} : Finset (Fin 5)) ≠ {h, j, o} := by
      intro e
      have : k ∈ ({h, j, o} : Finset (Fin 5)) := e ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with r | r | r
      exacts [hk r.symm, jk r.symm, ko r]
    -- `hab` with `hac`, `hab` with `hbd`, `hac` with `hbd`
    have case1 : ∀ W W' : Finset (Fin 5), ({h, j, k} : Finset (Fin 5)) = W →
        ({h, j, o} : Finset (Fin 5)) = W' → W = {h, a, b} → W' = {h, a, c} → j = a := by
      intro W W' r r' s s'
      exact (third a ha (by rw [r, s]; simp) (by rw [r', s']; simp)).symm
    have case2 : ∀ W W' : Finset (Fin 5), ({h, j, k} : Finset (Fin 5)) = W →
        ({h, j, o} : Finset (Fin 5)) = W' → W = {h, a, b} → W' = {h, b, d} → j = b := by
      intro W W' r r' s s'
      exact (third b hb (by rw [r, s]; simp) (by rw [r', s']; simp)).symm
    have case3 : j ∈ ({h, a, c} : Finset (Fin 5)) → j ∈ ({h, b, d} : Finset (Fin 5)) → False := by
      intro j1 j2
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hj, false_or] at j1 j2
      rcases j1 with rfl | rfl <;> rcases j2 with s | s
      exacts [ab s, ad s, bc s.symm, cd s]
    rcases T.only _ m1 q.1 with r | r | r <;> rcases T.only _ m2 q.2 with r' | r' | r'
    · exact absurd (r.trans r'.symm) diff
    · have ja := case1 _ _ r r' rfl rfl
      rw [r, r', ja]; linarith
    · have jb := case2 _ _ r r' rfl rfl
      rw [r, r', jb]; linarith
    · have ja := (third a ha (by rw [r]; simp) (by rw [r']; simp)).symm
      rw [r, r', ja]; linarith
    · exact absurd (r.trans r'.symm) diff
    · exact (case3 (r ▸ by simp) (r' ▸ by simp)).elim
    · have jb := (third b hb (by rw [r]; simp) (by rw [r']; simp)).symm
      rw [r, r', jb]; linarith
    · exact (case3 (r' ▸ by simp) (r ▸ by simp)).elim
    · exact absurd (r.trans r'.symm) diff

/-- (L), (B1), (B2), (B3) for a player of type P with `sigma <= 0`. -/
theorem props_P (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (h1 : Arm v h (lv v h)) : Props v h (U v h a b c d ∪ Low v h a b c d) := by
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
  refine ⟨fun z hz zK _ nl => lower_L H T z hz zK nl, ?_, ?_, ?_⟩
  · -- (B1)
    intro j jh z hz _ _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have jm : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    -- a point of `U` with `rho = 0` at `j`
    have dom : ∀ (x : Fin 5 → ℝ) (k : ℝ), x ∈ U v h a b c d → x h = lv v h + k →
        x j = v {h, j} - (lv v h + k) → h ≠ j → z h - lv v h < k →
        k < v {h, j} - z j - lv v h →
        ∃ x ∈ (U v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
      intro x k mx xh xj hj k1 k2
      exact ⟨x, Or.inl (Or.inl mx), dom_pair hj (by rw [xh, xj]; linarith)
        (by rw [xh]; linarith) (by rw [xj]; linarith)⟩
    have pick : ∀ cap : ℝ, z h - lv v h < cap →
        ∃ k, 0 ≤ k ∧ k < cap ∧ z h - lv v h < k ∧ k < v {h, j} - z j - lv v h := by
      intro cap cl
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min cl (show z h - lv v h < v {h, j} - z j - lv v h by linarith))
      exact ⟨k, by linarith, k2.trans_le (min_le_left _ _), k1, k2.trans_le (min_le_right _ _)⟩
    have nt' : ¬ ((j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) ∧
        (j = b ∨ j = c → lv v h + Ex v h {h, b, d} ≤ z h)) := fun ⟨q1, q2⟩ =>
      nt (thr H T h1 (z h) j lz q1 q2 jm)
    rw [← he, ← he'] at nt'
    rcases jm with r | r | r | r
    · have low : z h < lv v h + e := by
        refine not_le.1 fun q => nt' ⟨fun _ => q, fun q' => ?_⟩
        rcases q' with q' | q'
        · exact absurd (r.symm.trans q') ab
        · exact absurd (r.symm.trans q') ac
      obtain ⟨k, k0, kc, k1, k2⟩ := pick e (by linarith)
      obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * k + (D - e)) / 2 := ⟨_, rfl⟩
      have g1 : max 0 (be - (D - e)) = be - (D - e) := max_eq_right (by linarith)
      have g2 : max 0 (0 - (D - e')) = 0 := max_eq_left (by linarith)
      obtain ⟨x, mx, xh, xa, -⟩ := mk k 0 be k0 kc.le le_rfl (by linarith) (by linarith)
        (by rw [g1, g2]; linarith)
      rw [← r] at xa
      exact dom x k mx xh (by rw [xa]; ring) (r ▸ ha) k1 k2
    · have low : z h < lv v h + e' := by
        refine not_le.1 fun q => nt' ⟨fun q' => ?_, fun _ => q⟩
        rcases q' with q' | q'
        · exact absurd (q'.symm.trans r) ab
        · exact absurd (r.symm.trans q') bd
      obtain ⟨k, k0, kc, k1, k2⟩ := pick e' (by linarith)
      obtain ⟨al, hal⟩ : ∃ w, w = (D + 3 * k + (D - e')) / 2 := ⟨_, rfl⟩
      have g1 : max 0 (0 - (D - e)) = 0 := max_eq_left (by linarith)
      have g2 : max 0 (al - (D - e')) = al - (D - e') := max_eq_right (by linarith)
      obtain ⟨x, mx, xh, -, xb, -⟩ := mk k al 0 k0 (by linarith) (by linarith) le_rfl
        (by linarith) (by rw [g1, g2]; linarith)
      rw [← r] at xb
      exact dom x k mx xh (by rw [xb]; ring) (r ▸ hb) k1 k2
    · have low : z h < lv v h + e' := by
        refine not_le.1 fun q => nt' ⟨fun q' => ?_, fun _ => q⟩
        rcases q' with q' | q'
        · exact absurd (q'.symm.trans r) ac
        · exact absurd (r.symm.trans q') cd
      obtain ⟨k, k0, kc, k1, k2⟩ := pick e' (by linarith)
      have g1 : max 0 (e' - k - (D - e)) = 0 := max_eq_left (by linarith)
      have g2 : max 0 (D - e' + 2 * k - (D - e')) = 2 * k := by
        rw [max_eq_right (by linarith)]; ring
      obtain ⟨x, mx, xh, -, -, xc, -⟩ := mk k (D - e' + 2 * k) (e' - k) k0 (by linarith)
        (by linarith) (by linarith) (by linarith) (by rw [g1, g2]; linarith)
      rw [← r, g1] at xc
      exact dom x k mx xh (by rw [xc]; ring) (r ▸ hc) k1 k2
    · have low : z h < lv v h + e := by
        refine not_le.1 fun q => nt' ⟨fun _ => q, fun q' => ?_⟩
        rcases q' with q' | q'
        · exact absurd (q'.symm.trans r) bd
        · exact absurd (q'.symm.trans r) cd
      obtain ⟨k, k0, kc, k1, k2⟩ := pick e (by linarith)
      have g1 : max 0 (D - e + 2 * k - (D - e)) = 2 * k := by
        rw [max_eq_right (by linarith)]; ring
      have g2 : max 0 (e - k - (D - e')) = 0 := max_eq_left (by linarith)
      obtain ⟨x, mx, xh, -, -, -, xd⟩ := mk k (e - k) (D - e + 2 * k) k0 kc.le
        (by linarith) (by linarith) (by linarith) (by rw [g1, g2]; linarith)
      rw [← r, g2] at xd
      exact dom x k mx xh (by rw [xd]; ring) (r ▸ hd) k1 k2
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
    -- the point of `U` with excesses above `sig`
    have finish : ∀ eta al be ga de : ℝ, 0 < eta → k0 + eta ≤ e → 0 ≤ al → 0 ≤ be →
        al + be ≤ D + (k0 + eta) → ga = max 0 (be - (D - e)) → de = max 0 (al - (D - e')) →
        al + be + ga + de = D + 3 * (k0 + eta) →
        (sa + eta < al ∧ sb + eta < be) ∨ (sa + eta < al ∧ sc + eta < ga ∧
          al + ga ≤ e + (k0 + eta)) ∨ (sb + eta < be ∧ sd + eta < de ∧
          be + de ≤ e' + (k0 + eta)) →
        ∃ x ∈ (U v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
      intro eta al be ga de eta0 ke al0 be0 top eg ed tot way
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
      refine ⟨x, Or.inl (Or.inl mx), ?_⟩
      rcases way with ⟨w1, w2⟩ | ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩
      · exact dom_triple nab (by rw [xh, xa, xb]; linarith) gh (by rw [xa]; linarith)
          (by rw [xb]; linarith)
      · exact dom_triple nac (by rw [xh, xa, xc]; linarith) gh (by rw [xa]; linarith)
          (by rw [xc]; linarith)
      · exact dom_triple nbd (by rw [xh, xb, xd]; linarith) gh (by rw [xb]; linarith)
          (by rw [xd]; linarith)
    by_cases u1 : k0 + sa < e
    · obtain ⟨be0, hbe0⟩ : ∃ w, w = (D + 3 * k0 + (D - e) - sa) / 2 := ⟨_, rfl⟩
      have b0 : 0 ≤ be0 - (D - e) := by linarith
      by_cases on : sd = 0 ∧ be0 = sb
      · -- `z` is on `U`
        exfalso
        apply zK
        obtain ⟨s0, s1⟩ := on
        have g1 : max 0 (be0 - (D - e)) = sc := by rw [max_eq_right b0]; linarith
        have g2 : max 0 (sa - (D - e')) = 0 := max_eq_left (by linarith)
        refine Or.inl ⟨hz, k0, sa, sb, k00, by linarith, sa0, sb0, by linarith, ?_, by linarith,
          by linarith, by linarith, ?_, ?_⟩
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
          ∃ x ∈ (U v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
        intro eta eta0 small way
        obtain ⟨al, hal⟩ : ∃ w, w = sa + 2 * eta := ⟨_, rfl⟩
        obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e) - al) / 2 := ⟨_, rfl⟩
        rw [← hal, ← hbe] at way
        have g1 : max 0 (be - (D - e)) = be - (D - e) := max_eq_right (by linarith)
        have g2 : max 0 (al - (D - e')) = 0 := max_eq_left (by linarith)
        refine finish eta al be (be - (D - e)) 0 eta0 (by linarith) (by linarith) (by linarith)
          (by linarith) g1.symm g2.symm (by linarith) ?_
        rcases way with w | w
        · exact Or.inl ⟨by linarith, w⟩
        · exact Or.inr (Or.inl ⟨by linarith, w, by linarith⟩)
      rcases pos with p | p
      · obtain ⟨eta, x1, x2, x3⟩ := room (be0 - sb) (by linarith)
        exact point eta x1 x2 (Or.inl (by linarith))
      · obtain ⟨eta, x1, x2, x3⟩ := room (be0 - (D - e) - sc) (by linarith)
        exact point eta x1 x2 (Or.inr (by linarith))
    by_cases u2 : k0 + sb < e'
    · obtain ⟨al0, hal0⟩ : ∃ w, w = (D + 3 * k0 + (D - e') - sb) / 2 := ⟨_, rfl⟩
      have a0 : 0 ≤ al0 - (D - e') := by linarith
      by_cases on : sc = 0 ∧ al0 = sa
      · exfalso
        apply zK
        obtain ⟨s0, s1⟩ := on
        have g1 : max 0 (sb - (D - e)) = 0 := max_eq_left (by linarith)
        have g2 : max 0 (al0 - (D - e')) = sd := by rw [max_eq_right a0]; linarith
        refine Or.inl ⟨hz, k0, sa, sb, k00, by linarith, sa0, sb0, by linarith, ?_, by linarith,
          by linarith, by linarith, ?_, ?_⟩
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
          ∃ x ∈ (U v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
        intro eta eta0 small way
        obtain ⟨be, hbe⟩ : ∃ w, w = sb + 2 * eta := ⟨_, rfl⟩
        obtain ⟨al, hal⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e') - be) / 2 := ⟨_, rfl⟩
        rw [← hbe, ← hal] at way
        have g1 : max 0 (be - (D - e)) = 0 := max_eq_left (by linarith)
        have g2 : max 0 (al - (D - e')) = al - (D - e') := max_eq_right (by linarith)
        refine finish eta al be 0 (al - (D - e')) eta0 (by linarith) (by linarith) (by linarith)
          (by linarith) g1.symm g2.symm (by linarith) ?_
        rcases way with w | w
        · exact Or.inl ⟨w, by linarith⟩
        · exact Or.inr (Or.inr ⟨by linarith, w, by linarith⟩)
      rcases pos with p | p
      · obtain ⟨eta, x1, x2, x3⟩ := room (al0 - sa) (by linarith)
        exact point eta x1 x2 (Or.inl (by linarith))
      · obtain ⟨eta, x1, x2, x3⟩ := room (al0 - (D - e') - sd) (by linarith)
        exact point eta x1 x2 (Or.inr (by linarith))
    exact absurd (safe H T h1 z (lz h) S Sc hS P2 (by rw [← he, ← hk0, ← hsa]; linarith)
      (by rw [← he', ← hk0, ← hsb]; linarith)) ns
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ q
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

end P3

/-! ## Witness -/

/-- In hundredths: pairs 30, triple `012` 55, `013` 54, `024` 53, the others 45, four-sets 70. -/
def w5n (S : Finset (Fin 5)) : ℕ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 30
  else if S.card = 3 then
    (if S = {0, 1, 2} then 55 else if S = {0, 1, 3} then 54 else if S = {0, 2, 4} then 53 else 45)
  else if S.card = 4 then 70 else 100

noncomputable def w5v (S : Finset (Fin 5)) : ℝ := (w5n S : ℝ) / 100

theorem w5n_bounds : ∀ S : Finset (Fin 5),
    (S.card = 1 → w5n S = 0) ∧ (S.card = 2 → w5n S = 30) ∧
    (S.card = 3 → 45 ≤ w5n S ∧ w5n S ≤ 55) ∧ (S.card = 4 → w5n S = 70) := by decide

theorem w5n_h5 : ∀ p q : Fin 5, p ≠ q →
    ∑ j ∈ Finset.univ \ {p, q}, w5n {p, q, j} ≤ 100 + 2 * w5n {p, q} := by decide

theorem w5_val (S : Finset (Fin 5)) (k : ℕ) (h : w5n S = k) : w5v S = k / 100 := by
  unfold w5v; rw [h]

theorem w5_game : Game w5v where
  univ := by rw [w5_val _ 100 (by decide)]; norm_num
  single i := by rw [w5_val _ 0 ((w5n_bounds _).1 rfl)]; norm_num
  two S h := by rw [w5_val _ 30 ((w5n_bounds S).2.1 h)]; norm_num
  three S h := by
    have q := (w5n_bounds S).2.2.1 h
    unfold w5v
    have a : (45:ℝ) ≤ w5n S := by exact_mod_cast q.1
    have b : (w5n S : ℝ) ≤ 55 := by exact_mod_cast q.2
    constructor <;> linarith
  four S h := by rw [w5_val _ 70 ((w5n_bounds S).2.2.2 h)]; norm_num
  empty := by rw [w5_val _ 0 (by decide)]; norm_num

/-- External stability for the game `w5v`: player `0` has type P with `sigma < 0`, players `1`,
`2` are two-bad, player `3` has one bad triple, player `4` none. -/
theorem witnessTypeP : Game w5v ∧ P3.BadP w5v 0 1 2 3 4 ∧ ∃ Kh : Fin 5 → Set (Fin 5 → ℝ),
    Kh 0 = P3.U w5v 0 1 2 3 4 ∪ P3.Low w5v 0 1 2 3 4 ∧
    ∀ z ∈ VNM.imputations w5v, z ∉ VNM.core w5v ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core w5v ∪ ⋃ h, Kh h, VNM.Dominates w5v x z := by
  have G := w5_game
  have h5 : H5 w5v := by
    intro p q h
    have : ((∑ j ∈ Finset.univ \ {p, q}, w5n {p, q, j} : ℕ) : ℝ) ≤ 100 + 2 * w5n {p, q} := by
      exact_mod_cast w5n_h5 p q h
    rw [Nat.cast_sum] at this
    unfold Pn w5v
    rw [← Finset.sum_div]
    linarith
  have two : ∀ p q : Fin 5, p ≠ q → w5v {p, q} = 30/100 := fun p q h =>
    w5_val _ 30 ((w5n_bounds _).2.1 (Finset.card_pair h))
  have XU : ∀ h : Fin 5, ∀ U ∈ tri h, Ex w5v h U = w5v U - 60/100 + lv w5v h := by
    intro h U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  -- an upper bound of a level from the largest triple of the player
  have up : ∀ (h : Fin 5) (k : ℕ) (t : ℝ), 1/15 ≤ t → ((k:ℝ) / 100 - 40/100) / 2 ≤ t →
      (∀ x y : Fin 5, h ≠ x → h ≠ y → x ≠ y → w5n (Finset.univ \ {x, y}) ≤ k) →
      lv w5v h ≤ t := by
    intro h k t t1 t2 le
    refine lv_le h _ ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
      linarith
    · have q : (w5n (Finset.univ \ {x, y}) : ℝ) ≤ k := by
        exact_mod_cast le x y hx.symm hy.symm xy
      have q : w5v (Finset.univ \ {x, y}) ≤ k/100 := by unfold w5v; linarith
      rw [two h x hx.symm, two h y hy.symm]; linarith
  have lo : ∀ h : Fin 5, 1/15 ≤ lv w5v h := fun h => by
    refine le_trans ?_ (le_max_left _ _)
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  have arm : ∀ h j k x y : Fin 5, ∀ n : ℕ, [h, j, k, x, y].Nodup → w5n {h, j, k} = n →
      ((n:ℝ) / 100 - 40/100) / 2 ≤ lv w5v h := by
    intro h j k x y m n s
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨-, -, hx, hy⟩, -⟩ := n0
    have a := arm_le_lv (v := w5v) n
    rw [two h x hx, two h y hy, w5_val _ m s] at a
    linarith
  have l0 : lv w5v 0 = 3/40 := le_antisymm
    (up 0 55 _ (by norm_num) (by norm_num) (by decide))
    (le_trans (by norm_num) (arm 0 1 2 3 4 55 (by decide) (by decide)))
  have l1 : lv w5v 1 = 3/40 := le_antisymm
    (up 1 55 _ (by norm_num) (by norm_num) (by decide))
    (le_trans (by norm_num) (arm 1 0 2 3 4 55 (by decide) (by decide)))
  have l2 : lv w5v 2 = 3/40 := le_antisymm
    (up 2 55 _ (by norm_num) (by norm_num) (by decide))
    (le_trans (by norm_num) (arm 2 0 1 3 4 55 (by decide) (by decide)))
  have l3 : lv w5v 3 = 7/100 := le_antisymm
    (up 3 54 _ (by norm_num) (by norm_num) (by decide))
    (le_trans (by norm_num) (arm 3 0 1 2 4 54 (by decide) (by decide)))
  have l4 : lv w5v 4 ≤ 1/15 := up 4 53 _ le_rfl (by norm_num) (by decide)
  have ub : ∀ h : Fin 5, lv w5v h ≤ 3/40 := by
    intro h
    fin_cases h <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [l0]
    · rw [l1]
    · rw [l2]
    · rw [l3]; norm_num
    · exact l4.trans (by norm_num)
  have h1 : ∀ h : Fin 5, Arm w5v h (lv w5v h) := fun h u hu => by
    have four : w5v (Finset.univ.erase u) = 70/100 := by
      have : ∀ u : Fin 5, w5n (Finset.univ.erase u) = 70 := by decide
      exact w5_val _ 70 (this u)
    rw [two h u hu.symm, four]
    have := lo h
    norm_num
    linarith
  have badj : ∀ h : Fin 5, ∀ U ∈ tri h, 0 < Ex w5v h U →
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} := by
    intro h U hU b
    rw [XU h U hU] at b
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    have cases : ∀ U : Finset (Fin 5), U.card = 3 → w5n U = 45 ∨
        U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} := by decide
    rcases cases U hU.1.2 with q | q
    · rw [w5_val U 45 q] at b
      have := ub h
      norm_num at b
      linarith
    · exact q
  have exv : ∀ h : Fin 5, ∀ U ∈ tri h, ∀ k : ℕ, w5n U = k →
      Ex w5v h U = k / 100 - 60/100 + lv w5v h := by
    intro h U hU k s
    rw [XU h U hU, w5_val U k s]
  have mt : ∀ h x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
    fun h x y n => tri_mem h x y n
  have mem : ∀ h : Fin 5, ∀ U ∈ tri h, h ∈ U := fun h U hU => by
    simp only [tri, Finset.mem_filter] at hU
    exact hU.2
  have T0 : P3.BadP w5v 0 1 2 3 4 := by
    have e1 := exv 0 _ (mt 0 1 2 (by decide)) 55 (by decide)
    have e2 := exv 0 _ (mt 0 1 3 (by decide)) 54 (by decide)
    have e3 := exv 0 _ (mt 0 2 4 (by decide)) 53 (by decide)
    rw [l0] at e1 e2 e3
    exact ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e3]; norm_num,
      by rw [e1, e2]; norm_num, by rw [e2, e3]; norm_num, by rw [e1, e2, e3]; norm_num,
      fun U hU q => badj 0 U hU q⟩
  have o1 : ∀ U : Finset (Fin 5), 1 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} →
      U = {1, 0, 2} ∨ U = {1, 0, 3} := by decide
  have o2 : ∀ U : Finset (Fin 5), 2 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} →
      U = {2, 0, 1} ∨ U = {2, 0, 4} := by decide
  have o3 : ∀ U : Finset (Fin 5), 3 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} →
      U = {3, 0, 1} := by decide
  have o4 : ∀ U : Finset (Fin 5), 4 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} →
      U = {4, 0, 2} := by decide
  have T1 : TwoBad w5v 1 0 2 3 4 := by
    have e1 := exv 1 _ (mt 1 0 2 (by decide)) 55 (by decide)
    have e2 := exv 1 _ (mt 1 0 3 (by decide)) 54 (by decide)
    rw [l1] at e1 e2
    exact ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e1, e2]; norm_num,
      fun U hU q => o1 U (mem 1 U hU) (badj 1 U hU q)⟩
  have T2 : TwoBad w5v 2 0 1 4 3 := by
    have e1 := exv 2 _ (mt 2 0 1 (by decide)) 55 (by decide)
    have e2 := exv 2 _ (mt 2 0 4 (by decide)) 53 (by decide)
    rw [l2] at e1 e2
    exact ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e1, e2]; norm_num,
      fun U hU q => o2 U (mem 2 U hU) (badj 2 U hU q)⟩
  have T3 : TypeA w5v 3 0 1 2 4 := by
    have e1 := exv 3 _ (mt 3 0 1 (by decide)) 54 (by decide)
    rw [l3] at e1
    exact ⟨by decide, by rw [e1]; norm_num, fun U hU q => o3 U (mem 3 U hU) (badj 3 U hU q)⟩
  have G4 : ∀ U ∈ tri 4, Ex w5v 4 U ≤ 0 := by
    intro U hU
    by_contra c
    have c := not_le.1 c
    have e := o4 U (mem 4 U hU) (badj 4 U hU c)
    rw [exv 4 U hU 53 (by rw [e]; decide)] at c
    norm_num at c
    linarith
  refine ⟨G, T0, ![P3.U w5v 0 1 2 3 4 ∪ P3.Low w5v 0 1 2 3 4, K2 w5v 1 0 2 3 4,
    K2 w5v 2 0 1 4 3, ArmA w5v 3 0 1 2 4, Seg' w5v 4 0], rfl,
    external_of_props G h5 _ fun h => ?_⟩
  fin_cases h
  · exact P3.props_P G T0 (h1 0)
  · exact propsTwo G T1 (h1 1)
  · exact propsTwo G T2 (h1 2)
  · exact propsA G T3 (h1 3)
  · exact propsG G (by decide) G4 (h1 4)

#print axioms P3.core_L
#print axioms P3.props_P
#print axioms witnessTypeP

end VNM.Tops
