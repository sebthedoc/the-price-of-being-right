import TypeP5

/-!
# Type P with `sigma > 0`: the external side, with the faces `G1` to `G4`
(THEOREM-H5 draft 6, [22], [35], [41.3], [J.5] last paragraph)

The bad triples of `h` are `hab` (excess `D`, the largest), `hac` (excess `e`) and `hbd`
(excess `e' <= e`), with `sigma = e + e' - D > 0`.  Above the level `x_h = l + k`,
`x_j = w_j - x_h + rho_j`; below it `x_h = l - m`, `x_j = w_j - l + j'`.

* `InG`: the lower pieces `P1, P2, P4`, the tail and, in the tie, `T1'` and `Sigma`.
* `core_L`: (L) as a statement about real numbers only ([35]).
* `InUp`: `U` (`k >= sigma`), `G1, G2, G3` (cut by `x(hcd) >= v(hcd)`) and `G4` (`k <= sigma`).
* `props_G`: `InUp` with the lower pieces has (L), (B1), (B2), (B3).
* `witnessTypeG`: external stability for a game in which the player `0` has `sigma > 0`.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace PG

/-- The lower pieces: depth `m` and `(a', b', c', d')`. -/
def InG (D e e' m a b c d : ℝ) : Prop :=
  -- P1
  (-(e + e' - D) ≤ m ∧ m ≤ e / 3 ∧ a = 2 * D - e - 2 * b ∧ c = b - (D - e) ∧ d = m ∧
    D - e + m ≤ b ∧ D - e - m ≤ b ∧ b ≤ D - (e + m) / 2) ∨
  -- P2
  (-(e + e' - D) ≤ m ∧ m ≤ e' / 3 ∧ b = 2 * D - e' - 2 * a ∧ c = m ∧ d = a - (D - e') ∧
    e ≤ a ∧ D - e' + m ≤ a ∧ a ≤ D - (e' + m) / 2) ∨
  -- P4
  (-(e + e' - D) ≤ m ∧ m ≤ e + e' - D ∧ a = e ∧ c = m ∧ d = e' - (e + e' - D) - b ∧ m ≤ b ∧
    e' - 2 * (e + e' - D) ≤ b ∧ b ≤ e' - (e + e' - D) + m ∧ m ≤ e' - (e + e' - D) - b) ∨
  -- tail
  (e / 3 ≤ m ∧ (e' < e ∨ e < 3 * (e + e' - D) ∨ m ≤ D - 2 * e / 3) ∧ a = e / 3 ∧
    b = D - 2 * e / 3 ∧ c = e / 3 ∧ d = m) ∨
  -- T1'
  (e' = e ∧ 3 * (e + e' - D) ≤ e ∧ e / 3 ≤ m ∧ m ≤ D - 2 * e / 3 ∧ a = D - 2 * e / 3 ∧
    b = e / 3 ∧ c = e / 3 ∧ d = m) ∨
  -- Sigma
  (e' = e ∧ 3 * (e + e' - D) ≤ e ∧ 2 * D - 5 * e / 3 ≤ m ∧ a = D - 2 * e / 3 ∧
    b = D - 2 * e / 3 ∧ c = m - (2 * D - 5 * e / 3) + e / 3 ∧ d = D - 2 * e / 3)

/-- The constants of type P with `sigma > 0`. -/
structure Par (D e e' : ℝ) : Prop where
  e'0 : 0 < e'
  le : e' ≤ e
  leD : e ≤ D
  sig : 0 < e + e' - D

theorem InG.sum {D e e' m a b c d : ℝ} (P : Par D e e') (h : InG D e e' m a b c d) :
    a + b + c + d = D + m ∧ -(e + e' - D) ≤ m ∧ -(e + e' - D) ≤ a ∧ -(e + e' - D) ≤ b ∧
      -(e + e' - D) ≤ c ∧ -(e + e' - D) ≤ d := by
  obtain ⟨e0, le, leD, sig⟩ := P
  rcases h with ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _⟩
  all_goals
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- No point of the pieces of depth below `m` dominates the target. -/
structure Free (D e e' m ta tb tc td : ℝ) : Prop where
  T : ∀ k a b c d, InG D e e' k a b c d → k < m → ta < a → tb < b → a + b ≤ k + D → False
  S : ∀ k a b c d, InG D e e' k a b c d → k < m → ta < a → tc < c → a + c ≤ k + e → False
  R : ∀ k a b c d, InG D e e' k a b c d → k < m → tb < b → td < d → b + d ≤ k + e' → False
  pa : ∀ k a b c d, InG D e e' k a b c d → k < m → ta < a → a ≤ k → False
  pb : ∀ k a b c d, InG D e e' k a b c d → k < m → tb < b → b ≤ k → False
  pc : ∀ k a b c d, InG D e e' k a b c d → k < m → tc < c → c ≤ k → False
  pd : ∀ k a b c d, InG D e e' k a b c d → k < m → td < d → d ≤ k → False

/-- (L) for type P with `sigma > 0` ([35]). -/
theorem core_L {D e e' m ta tb tc td : ℝ} (P : Par D e e') (m0 : 0 < m)
    (tot : ta + tb + tc + td = D + m) (F : Free D e e' m ta tb tc td) :
    InG D e e' m ta tb tc td := by
  have P' := P
  obtain ⟨e'0, le, leD, sig⟩ := P'
  have e0 : 0 < e := by linarith
  have se' : e + e' - D ≤ e' := by linarith
  -- the pieces
  have p1 : ∀ k b : ℝ, -(e + e' - D) ≤ k → k ≤ e / 3 → D - e + k ≤ b → D - e - k ≤ b →
      b ≤ D - (e + k) / 2 → InG D e e' k (2 * D - e - 2 * b) b (b - (D - e)) k :=
    fun k b k0 k1 b1 b2 b3 => Or.inl ⟨k0, k1, rfl, rfl, rfl, b1, b2, b3⟩
  have p2 : ∀ k a : ℝ, -(e + e' - D) ≤ k → k ≤ e' / 3 → e ≤ a → D - e' + k ≤ a →
      a ≤ D - (e' + k) / 2 → InG D e e' k a (2 * D - e' - 2 * a) k (a - (D - e')) :=
    fun k a k0 k1 a1 a2 a3 => Or.inr (Or.inl ⟨k0, k1, rfl, rfl, rfl, a1, a2, a3⟩)
  have p4 : ∀ k b : ℝ, -(e + e' - D) ≤ k → k ≤ e + e' - D → k ≤ b →
      e' - 2 * (e + e' - D) ≤ b → b ≤ e' - (e + e' - D) + k → k ≤ e' - (e + e' - D) - b →
      InG D e e' k e b k (e' - (e + e' - D) - b) :=
    fun k b k0 k1 b1 b2 b3 b4 => Or.inr (Or.inr (Or.inl ⟨k0, k1, rfl, rfl, rfl, b1, b2, b3, b4⟩))
  have t1 : ∀ k : ℝ, e / 3 ≤ k → (e' < e ∨ e < 3 * (e + e' - D) ∨ k ≤ D - 2 * e / 3) →
      InG D e e' k (e / 3) (D - 2 * e / 3) (e / 3) k :=
    fun k k1 k2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨k1, k2, rfl, rfl, rfl, rfl⟩)))
  -- `m` beyond the end of the tail in the tie
  by_cases tie : e' = e ∧ 3 * (e + e' - D) ≤ e ∧ D - 2 * e / 3 < m
  · obtain ⟨eq, s3, mq⟩ := tie
    have q1 : e ≤ D - 2 * e / 3 := by linarith
    have T1 : InG D e e' (D - 2 * e / 3) (e / 3) (D - 2 * e / 3) (e / 3) (D - 2 * e / 3) :=
      t1 _ (by linarith) (Or.inr (Or.inr le_rfl))
    have T1' : InG D e e' (D - 2 * e / 3) (D - 2 * e / 3) (e / 3) (e / 3) (D - 2 * e / 3) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨eq, s3, by linarith, le_rfl, rfl, rfl, rfl, rfl⟩))))
    have hd : D - 2 * e / 3 ≤ td := not_lt.1 fun n => F.pd _ _ _ _ _ T1 mq n le_rfl
    have hb : D - 2 * e / 3 ≤ tb := not_lt.1 fun n => F.pb _ _ _ _ _ T1 mq n le_rfl
    have ha : D - 2 * e / 3 ≤ ta := not_lt.1 fun n => F.pa _ _ _ _ _ T1' mq n le_rfl
    have hc : e / 3 ≤ tc := by
      by_contra n
      obtain ⟨k, k1, k2⟩ := exists_between (max_lt (not_le.1 n) (show (0:ℝ) < e / 3 by linarith))
      have u1 := (le_max_left _ _).trans_lt k1
      have u2 := (le_max_right _ _).trans_lt k1
      exact F.pc _ _ _ _ _ (p1 k (D - e + k) (by linarith) k2.le le_rfl (by linarith)
        (by linarith)) (by linarith) (by linarith) (by linarith)
    have mb : 2 * D - 5 * e / 3 ≤ m := by linarith
    have sg : ∀ k : ℝ, 2 * D - 5 * e / 3 ≤ k → InG D e e' k (D - 2 * e / 3) (D - 2 * e / 3)
        (k - (2 * D - 5 * e / 3) + e / 3) (D - 2 * e / 3) := fun k k1 =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨eq, s3, k1, rfl, rfl, rfl, rfl⟩))))
    have hc2 : m - (2 * D - 5 * e / 3) + e / 3 ≤ tc := by
      by_contra n
      have n := not_le.1 n
      obtain ⟨k, k1, k2⟩ := exists_between (max_lt (show 2 * D - 5 * e / 3 < m by linarith)
        (show tc + (2 * D - 5 * e / 3) - e / 3 < m by linarith))
      have u1 := (le_max_left _ _).trans_lt k1
      have u2 := (le_max_right _ _).trans_lt k1
      exact F.pc _ _ _ _ _ (sg k u1.le) k2 (by linarith) (by linarith)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨eq, s3, mb, by linarith, by linarith,
      by linarith, by linarith⟩))))
  -- the tail reaches `m`
  have tl : e' < e ∨ e < 3 * (e + e' - D) ∨ m ≤ D - 2 * e / 3 := by
    rcases lt_or_eq_of_le le with lt | eq
    · exact Or.inl lt
    rcases lt_or_ge e (3 * (e + e' - D)) with s | s
    · exact Or.inr (Or.inl s)
    exact Or.inr (Or.inr (not_lt.1 fun q => tie ⟨eq, s, q⟩))
  have tl' : ∀ k, k < m → (e' < e ∨ e < 3 * (e + e' - D) ∨ k ≤ D - 2 * e / 3) := fun k km =>
    tl.imp_right (Or.imp_right fun q => km.le.trans q)
  -- the pairs
  have hd : m ≤ td := by
    by_contra n
    obtain ⟨k, k1, k2⟩ := exists_between (max_lt (not_le.1 n) m0)
    have u1 := (le_max_left _ _).trans_lt k1
    have u2 := (le_max_right _ _).trans_lt k1
    rcases le_or_gt k (e / 3) with j | j
    · exact F.pd _ _ _ _ _ (p1 k (D - e + k) (by linarith) j le_rfl (by linarith) (by linarith))
        k2 u1 le_rfl
    · exact F.pd _ _ _ _ _ (t1 k j.le (tl' k k2)) k2 u1 le_rfl
  have ha : min m (e / 3) ≤ ta := by
    by_contra n
    obtain ⟨k, k1, k2⟩ := exists_between (max_lt (not_le.1 n)
      (lt_min m0 (show (0:ℝ) < e / 3 by linarith)))
    have u1 := (le_max_left _ _).trans_lt k1
    have u2 := (le_max_right _ _).trans_lt k1
    have v1 := k2.trans_le (min_le_left _ _)
    have v2 := k2.trans_le (min_le_right _ _)
    exact F.pa _ _ _ _ _ (p1 k (D - (e + k) / 2) (by linarith) v2.le (by linarith) (by linarith)
      le_rfl) v1 (by linarith) (by linarith)
  have hc : min m (e / 3) ≤ tc := by
    by_contra n
    obtain ⟨k, k1, k2⟩ := exists_between (max_lt (not_le.1 n)
      (lt_min m0 (show (0:ℝ) < e / 3 by linarith)))
    have u1 := (le_max_left _ _).trans_lt k1
    have u2 := (le_max_right _ _).trans_lt k1
    have v1 := k2.trans_le (min_le_left _ _)
    have v2 := k2.trans_le (min_le_right _ _)
    exact F.pc _ _ _ _ _ (p1 k (D - e + k) (by linarith) v2.le le_rfl (by linarith)
      (by linarith)) v1 (by linarith) (by linarith)
  have hb : min m (min (e' / 3) ((e' - (e + e' - D)) / 2)) ≤ tb := by
    by_contra n
    have n := not_le.1 n
    have mm : -(e + e' - D) < min m (min (e' / 3) ((e' - (e + e' - D)) / 2)) :=
      lt_of_lt_of_le (show -(e + e' - D) < 0 by linarith)
        (le_min m0.le (le_min (by linarith) (by linarith)))
    obtain ⟨k, k1, k2⟩ := exists_between (max_lt n mm)
    have u1 := (le_max_left _ _).trans_lt k1
    have u2 := (le_max_right _ _).trans_lt k1
    have v1 := k2.trans_le (min_le_left _ _)
    have v2 := k2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have v3 := k2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rcases le_or_gt k (e' - 2 * (e + e' - D)) with j | j
    · exact F.pb _ _ _ _ _ (p2 k (D - (e' + k) / 2) u2.le v2.le (by linarith) (by linarith)
        le_rfl) v1 (by linarith) (by linarith)
    · exact F.pb _ _ _ _ _ (p4 k k u2.le (by linarith) le_rfl (by linarith) (by linarith)
        (by linarith)) v1 u1 le_rfl
  have p0 : 0 < min m (e / 3) := lt_min m0 (by linarith)
  have b00 : 0 ≤ min m (min (e' / 3) ((e' - (e + e' - D)) / 2)) :=
    le_min m0.le (le_min (by linarith) (by linarith))
  have a0 : 0 < ta := p0.trans_le ha
  have b0 : 0 ≤ tb := b00.trans hb
  have c0 : 0 < tc := p0.trans_le hc
  -- `P1`, `P2`, `P4` at the level
  have q1 : ∀ b : ℝ, D - e ≤ b → b ≤ D - e / 2 →
      InG D e e' 0 (2 * D - e - 2 * b) b (b - (D - e)) 0 := fun b b1 b2 =>
    p1 0 b (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have q2 : ∀ a : ℝ, e ≤ a → D - e' ≤ a → a ≤ D - e' / 2 →
      InG D e e' 0 a (2 * D - e' - 2 * a) 0 (a - (D - e')) := fun a a1 a2 a3 =>
    p2 0 a (by linarith) (by linarith) a1 (by linarith) (by linarith)
  have q4 : ∀ b : ℝ, 0 ≤ b → e' - 2 * (e + e' - D) ≤ b → b ≤ D - e →
      InG D e e' 0 e b 0 (e' - (e + e' - D) - b) := fun b b1 b2 b3 =>
    p4 0 b (by linarith) sig.le b1 b2 (by linarith) (by linarith)
  rcases lt_or_ge (D - e) tb with c2 | c2
  · -- `b > B`
    have ae : ta < e := by linarith
    by_cases g : ta + 2 * tc < e
    · exfalso
      obtain ⟨b, b1, b2⟩ := exists_between (show D - e + tc < D - (e + ta) / 2 by linarith)
      exact F.S _ _ _ _ _ (q1 b (by linarith) (by linarith)) m0 (by linarith) (by linarith)
        (by linarith)
    have g := not_lt.1 g
    have le2 : ta + 2 * tb ≤ 2 * D - e := by linarith
    rcases lt_or_eq_of_le le2 with st | eq
    · exfalso
      obtain ⟨b, b1, b2⟩ := exists_between (show tb < (2 * D - e - ta) / 2 by linarith)
      exact F.T _ _ _ _ _ (q1 b (by linarith) (by linarith)) m0 (by linarith) b1 (by linarith)
    have dm : td = m := by linarith
    have ac : ta + 2 * tc = e := by linarith
    rcases le_or_gt m (e / 3) with j | j
    · rw [min_eq_left j] at ha hc
      exact Or.inl ⟨by linarith, j, by linarith, by linarith, dm, by linarith, by linarith,
        by linarith⟩
    · rw [min_eq_right j.le] at ha hc
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j.le, tl, by linarith, by linarith, by linarith, dm⟩)))
  rcases lt_or_ge ta e with c3 | c3
  · -- `b <= B` and `a < e`
    exfalso
    rcases lt_or_eq_of_le c2 with k | k
    · rcases lt_or_ge tb (e' - 2 * (e + e' - D)) with j | j
      · obtain ⟨b, b1, b2⟩ := exists_between j
        have q := q2 (D - (e' + b) / 2) (by linarith) (by linarith) (by linarith)
        exact F.T _ _ _ _ _ q m0 (by linarith) (by linarith) (by linarith)
      · obtain ⟨b, b1, b2⟩ := exists_between k
        exact F.T _ _ _ _ _ (q4 b (by linarith) (by linarith) b2.le) m0 c3 b1 (by linarith)
    · obtain ⟨b, b1, b2⟩ := exists_between (show tb < (2 * D - e - ta) / 2 by linarith)
      exact F.T _ _ _ _ _ (q1 b (by linarith) (by linarith)) m0 (by linarith) b1 (by linarith)
  -- `a >= e` and `b <= B`
  rcases lt_or_ge tb (e' - 2 * (e + e' - D)) with c4 | c4
  · by_cases g : tb + 2 * td < e'
    · exfalso
      obtain ⟨a, a1, a2⟩ := exists_between (show max e (D - e' + td) < D - (e' + tb) / 2 from
        max_lt (by linarith) (by linarith))
      have u1 := (le_max_left _ _).trans_lt a1
      have u2 := (le_max_right _ _).trans_lt a1
      exact F.R _ _ _ _ _ (q2 a u1.le (by linarith) (by linarith)) m0 (by linarith) (by linarith)
        (by linarith)
    have g := not_lt.1 g
    by_cases st : 2 * ta + tb < 2 * D - e'
    · exfalso
      obtain ⟨a, a1, a2⟩ := exists_between (show ta < D - (e' + tb) / 2 by linarith)
      exact F.T _ _ _ _ _ (q2 a (by linarith) (by linarith) (by linarith)) m0 a1 (by linarith)
        (by linarith)
    have st := not_lt.1 st
    rcases le_or_gt m (e / 3) with j | j
    · rw [min_eq_left j] at ha hc
      have cm : tc = m := by linarith
      have bd : tb + 2 * td = e' := by linarith
      have bm : m ≤ tb := by
        by_contra n
        have n := not_le.1 n
        have bb : min (e' / 3) ((e' - (e + e' - D)) / 2) ≤ tb := by
          rcases le_total m (min (e' / 3) ((e' - (e + e' - D)) / 2)) with k | k
          · rw [min_eq_left k] at hb; linarith
          · rwa [min_eq_right k] at hb
        rcases le_total (e' / 3) ((e' - (e + e' - D)) / 2) with k | k
        · rw [min_eq_left k] at bb; linarith
        · rw [min_eq_right k] at bb; linarith
      exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, cm, by linarith, c3,
        by linarith, by linarith⟩)
    · rw [min_eq_right j.le] at ha hc
      have bb : min (e' / 3) ((e' - (e + e' - D)) / 2) ≤ tb := by
        rw [min_eq_right] at hb
        · exact hb
        · exact (min_le_left _ _).trans (by linarith)
      rcases le_or_gt (3 * (e + e' - D)) e' with s | s
      swap
      · exfalso; rw [min_eq_right (by linarith)] at bb; linarith
      rw [min_eq_left (by linarith)] at bb
      -- only equality is left: the point of `T1'`
      have eq : e' = e := by linarith
      have s3 : 3 * (e + e' - D) ≤ e := by linarith
      have q : m ≤ D - 2 * e / 3 := not_lt.1 fun n => tie ⟨eq, s3, n⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eq, s3, j.le, q, by linarith, by linarith,
        by linarith, by linarith⟩))))
  rcases le_or_gt m (e / 3) with j | j
  · rw [min_eq_left j] at ha hc
    have bd : tb + td ≤ D - e := by linarith
    rcases lt_or_eq_of_le bd with st | eq
    · exfalso
      obtain ⟨b, b1, b2⟩ := exists_between (show tb < D - e - td by linarith)
      exact F.R _ _ _ _ _ (q4 b (by linarith) (by linarith) (by linarith)) m0 b1 (by linarith)
        (by linarith)
    have ae : ta = e := by linarith
    have cm : tc = m := by linarith
    have bm : m ≤ tb := by
      by_contra n
      have n := not_le.1 n
      have bb : min (e' / 3) ((e' - (e + e' - D)) / 2) ≤ tb := by
        rcases le_total m (min (e' / 3) ((e' - (e + e' - D)) / 2)) with k | k
        · rw [min_eq_left k] at hb; linarith
        · rwa [min_eq_right k] at hb
      rcases le_total (e' / 3) ((e' - (e + e' - D)) / 2) with k | k
      · rw [min_eq_left k] at bb; linarith
      · rw [min_eq_right k] at bb; linarith
    have ms : m ≤ e + e' - D := by linarith
    exact Or.inr (Or.inr (Or.inl ⟨by linarith, ms, ae, cm, by linarith, bm, c4, by linarith,
      by linarith⟩))
  · rw [min_eq_right j.le] at ha hc
    have bb : min (e' / 3) ((e' - (e + e' - D)) / 2) ≤ tb := by
      rw [min_eq_right] at hb
      · exact hb
      · exact (min_le_left _ _).trans (by linarith)
    have top : tb ≤ e' - (e + e' - D) - e / 3 := by linarith
    have se : e / 3 ≤ e + e' - D := by linarith
    rw [min_eq_right (by linarith)] at bb
    have eq : e' = e := by linarith
    have s3 : 3 * (e + e' - D) ≤ e := by linarith
    have q : m ≤ D - 2 * e / 3 := not_lt.1 fun n => tie ⟨eq, s3, n⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eq, s3, j.le, q, by linarith, by linarith,
      by linarith, by linarith⟩))))

/-! ## The game -/

/-- `hab` (the largest), `hac`, `hbd` are the bad triples of `h`, with `e + e' > D`. -/
structure BadG (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bab : 0 < Ex v h {h, a, b}
  bac : 0 < Ex v h {h, a, c}
  bbd : 0 < Ex v h {h, b, d}
  le1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  le2 : Ex v h {h, b, d} ≤ Ex v h {h, a, c}
  sig : Ex v h {h, a, b} < Ex v h {h, a, c} + Ex v h {h, b, d}
  only : ∀ U ∈ tri h, 0 < Ex v h U → U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, b, d}

/-- The upper pieces: level `l + k` and `rho = (al, be, ga, de)`; `r` is the excess of `hcd`. -/
def InUp (D e e' r k al be ga de : ℝ) : Prop :=
  0 ≤ k ∧ 0 ≤ al ∧ 0 ≤ be ∧ 0 ≤ ga ∧ 0 ≤ de ∧ al + be + ga + de = D + 3 * k ∧
  -- U
  ((e + e' - D ≤ k ∧ k ≤ e ∧ al + be ≤ D + k ∧ ga = max 0 (be - (D - e)) ∧
    de = max 0 (al - (D - e'))) ∨
  (k ≤ e + e' - D ∧
    -- G1
    ((de = 0 ∧ ga = be - (D - e) ∧ al + be ≤ D + k) ∨
    -- G2
    (ga = 0 ∧ de = al - (D - e') ∧ e + k ≤ al) ∨
    -- G3
    (al + ga = e + k ∧ be + de = D - e + 2 * k ∧ D + k ≤ al + be ∧ k + r ≤ ga + de) ∨
    -- G4
    (al = e + k ∧ ga = 0 ∧ be + de = D - e + 2 * k ∧ D - e - (e + e' - D) + k ≤ be ∧
      be ≤ D - e))))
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

theorem facts (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) : Facts v h a b c d := by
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


/-- The upper pieces. -/
def Upp (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ ∃ k al be ga de : ℝ,
    InUp (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
      k al be ga de ∧
    x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
    x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
    x d = v {h, d} - (lv v h + k) + de}

/-- The lower pieces. -/
def Low (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ ∃ m ja jb jc jd : ℝ, m ≤ lv v h ∧
    InG (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd ∧
    x h = lv v h - m ∧ x a = v {h, a} - lv v h + ja ∧ x b = v {h, b} - lv v h + jb ∧
    x c = v {h, c} - lv v h + jc ∧ x d = v {h, d} - lv v h + jd}

theorem par {h a b c d : Fin 5} (T : BadG v h a b c d) :
    Par (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) :=
  ⟨T.bbd, T.le2, T.le1, by linarith [T.sig]⟩

theorem mkUp (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) (k al be ga de : ℝ)
    (I : InUp (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d})
      k al be ga de) :
    ∃ x ∈ Upp v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
      x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
      x d = v {h, d} - (lv v h + k) + de := by
  have n := T.nodup
  have F := facts H T
  have I' := I
  obtain ⟨k0, al0, be0, ga0, de0, tot, way⟩ := I'
  have ke : k ≤ Ex v h {h, a, c} := by
    have := T.le1
    have := T.le2
    rcases way with ⟨-, w, -⟩ | ⟨w, -⟩ <;> linarith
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

theorem mkL (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) (m ja jb jc jd : ℝ)
    (mg : m ≤ lv v h)
    (I : InG (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) m ja jb jc jd) :
    ∃ x ∈ Low v h a b c d, x h = lv v h - m ∧ x a = v {h, a} - lv v h + ja ∧
      x b = v {h, b} - lv v h + jb ∧ x c = v {h, c} - lv v h + jc ∧
      x d = v {h, d} - lv v h + jd := by
  have n := T.nodup
  have F := facts H T
  obtain ⟨tot, m1, a0, b0, c0, d0⟩ := I.sum (par T)
  have sg : Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ lv v h - 1/100 := by
    have := T.le1
    have := T.le2
    linarith [F.s2]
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

/-- (L): [35]. -/
theorem lower_L (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ Upp v h a b c d ∪ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ (Upp v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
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
  have no : ∀ x, x ∈ Upp v h a b c d ∪ Low v h a b c d → VNM.Dominates v x z → False :=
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
      ∃ x ∈ Upp v h a b c d ∪ Low v h a b c d, x h = lv v h - k ∧
        x a = v {h, a} - lv v h + ja ∧ x b = v {h, b} - lv v h + jb ∧
        x c = v {h, c} - lv v h + jc ∧ x d = v {h, d} - lv v h + jd := by
    intro k ja jb jc jd km I
    obtain ⟨x, mx, r⟩ := mkL H T k ja jb jc jd (by linarith) I
    exact ⟨x, Or.inr mx, r⟩
  have pairD : ∀ (j : Fin 5) (x : Fin 5 → ℝ) (k y : ℝ), h ≠ j →
      x ∈ Upp v h a b c d ∪ Low v h a b c d → k < m → x h = lv v h - k →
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

/-- The threshold of `h` at the partner `j` is met. -/
theorem thr (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d)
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
    have q : lv v h + Ex v h {h, b, d} ≤ t := by
      rcases jm with r | r | r | r
      · have := ta (Or.inl r); linarith [T.le2]
      · exact tb (Or.inl r)
      · exact tb (Or.inr r)
      · have := ta (Or.inr r); linarith [T.le2]
    have := T.le1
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

/-- `h` is safe if `k0 >= sigma`, `k0 + sig_a >= e` and `k0 + sig_b >= e'`. -/
theorem safe (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d)
    (h1 : Arm v h (lv v h)) (z : Fin 5 → ℝ) (l : Lev v h (z h)) (S : Finset (Fin 5))
    (Sc : S.card = 3) (hS : h ∈ S)
    (ks : Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ z h - lv v h) (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q)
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
      Ex v h {h, j, k} + Ex v h {h, x, o} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
    intro j k x o nn
    have nn0 := nn
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at nn0
    obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn0
    have m1 : ({h, j, k} : Finset (Fin 5)) ∈ tri h := tri_mem h j k (by simp [hj, hk, jk])
    have m2 : ({h, x, o} : Finset (Fin 5)) ∈ tri h := tri_mem h x o (by simp [hx, ho, xo])
    by_cases q : 0 < Ex v h {h, j, k} ∧ 0 < Ex v h {h, x, o}
    swap
    · have := good _ m1 _ m2 q
      linarith
    have dis : ∀ w : Fin 5, h ≠ w → w ∈ ({h, j, k} : Finset (Fin 5)) →
        w ∈ ({h, x, o} : Finset (Fin 5)) → False := by
      intro w hw u1 u2
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hw, false_or] at u1 u2
      rcases u1 with rfl | rfl <;> rcases u2 with r | r
      exacts [jx r, jo r, kx r, ko r]
    rcases T.only _ m1 q.1 with r | r | r <;> rcases T.only _ m2 q.2 with r' | r' | r' <;>
      rw [r, r'] at dis ⊢
    all_goals first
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


set_option maxHeartbeats 2000000 in
/-- (L), (B1), (B2), (B3) for a player of type P with `sigma > 0`. -/
theorem props_G (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d)
    (h1 : Arm v h (lv v h)) : Props v h (Upp v h a b c d ∪ Low v h a b c d) := by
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
  -- the fourth triple is good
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
  obtain ⟨D, hD⟩ : ∃ w, w = Ex v h {h, a, b} := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ w, w = Ex v h {h, a, c} := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ w, w = Ex v h {h, b, d} := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ w, w = Ex v h {h, c, d} := ⟨_, rfl⟩
  rw [← hD, ← he] at e1
  rw [← he, ← he'] at e2
  rw [← he'] at e0
  rw [← hD, ← he, ← he'] at sg
  rw [← hr] at rcd
  have mk : ∀ k al be ga de : ℝ, InUp D e e' r k al be ga de →
      ∃ x ∈ Upp v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
        x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
        x d = v {h, d} - (lv v h + k) + de := by
    intro k al be ga de I
    rw [hD, he, he', hr] at I
    exact mkUp H T k al be ga de I
  refine ⟨fun z hz zK _ nl => lower_L H T z hz zK nl, ?_, ?_, ?_⟩
  · -- (B1)
    intro j jh z hz _ _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have jm : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    have dom : ∀ (x : Fin 5 → ℝ) (k : ℝ), x ∈ Upp v h a b c d → x h = lv v h + k →
        x j = v {h, j} - (lv v h + k) → h ≠ j → z h - lv v h < k →
        k < v {h, j} - z j - lv v h →
        ∃ x ∈ (Upp v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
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
      obtain ⟨x, mx, xh, xa, -⟩ := mk _ _ _ _ _ I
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
      obtain ⟨x, mx, xh, -, xb, -⟩ := mk _ _ _ _ _ I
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
      obtain ⟨x, mx, xh, -, -, xc, -⟩ := mk _ _ _ _ _ I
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
      obtain ⟨x, mx, xh, -, -, -, xd⟩ := mk _ _ _ _ _ I
      rw [← rj] at xd
      exact dom x k mx xh (by rw [xd]; ring) (rj ▸ hd) k1 k2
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
    -- `z` itself is a point of an upper piece
    have onz : InUp D e e' r k0 sa sb sc sd → False := by
      intro I
      apply zK
      rw [hD, he, he', hr] at I
      exact Or.inl ⟨hz, k0, sa, sb, sc, sd, I, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
    -- a point of the upper pieces with excesses above `sig`
    have finish : ∀ eta al be ga de : ℝ, 0 < eta → InUp D e e' r (k0 + eta) al be ga de →
        (sa + eta < al ∧ sb + eta < be ∧ al + be ≤ D + (k0 + eta)) ∨
        (sa + eta < al ∧ sc + eta < ga ∧ al + ga ≤ e + (k0 + eta)) ∨
        (sb + eta < be ∧ sd + eta < de ∧ be + de ≤ e' + (k0 + eta)) ∨
        (sc + eta < ga ∧ sd + eta < de ∧ ga + de ≤ (k0 + eta) + r) →
        ∃ x ∈ (Upp v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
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
      refine ⟨x, Or.inl (Or.inl mx), ?_⟩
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
            ∃ x ∈ (Upp v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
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
            ∃ x ∈ (Upp v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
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
          ∃ x ∈ (Upp v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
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
        ∃ x ∈ (Upp v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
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
          ∃ x ∈ (Upp v h a b c d ∪ Low v h a b c d) ∪ VNM.core v, VNM.Dominates v x z := by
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
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ q
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

end PG

/-! ## Witness -/

/-- In hundredths: pairs 30, triple `012` 55, `013` and `024` 54, the others 45, four-sets 70. -/
def w6n (S : Finset (Fin 5)) : ℕ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 30
  else if S.card = 3 then
    (if S = {0, 1, 2} then 55 else if S = {0, 1, 3} then 54 else if S = {0, 2, 4} then 54 else 45)
  else if S.card = 4 then 70 else 100

noncomputable def w6v (S : Finset (Fin 5)) : ℝ := (w6n S : ℝ) / 100

theorem w6n_bounds : ∀ S : Finset (Fin 5),
    (S.card = 1 → w6n S = 0) ∧ (S.card = 2 → w6n S = 30) ∧
    (S.card = 3 → 45 ≤ w6n S ∧ w6n S ≤ 55) ∧ (S.card = 4 → w6n S = 70) := by decide

theorem w6n_h5 : ∀ p q : Fin 5, p ≠ q →
    ∑ j ∈ Finset.univ \ {p, q}, w6n {p, q, j} ≤ 100 + 2 * w6n {p, q} := by decide

theorem w6_val (S : Finset (Fin 5)) (k : ℕ) (h : w6n S = k) : w6v S = k / 100 := by
  unfold w6v; rw [h]

theorem w6_game : Game w6v where
  univ := by rw [w6_val _ 100 (by decide)]; norm_num
  single i := by rw [w6_val _ 0 ((w6n_bounds _).1 rfl)]; norm_num
  two S h := by rw [w6_val _ 30 ((w6n_bounds S).2.1 h)]; norm_num
  three S h := by
    have q := (w6n_bounds S).2.2.1 h
    unfold w6v
    have a : (45:ℝ) ≤ w6n S := by exact_mod_cast q.1
    have b : (w6n S : ℝ) ≤ 55 := by exact_mod_cast q.2
    constructor <;> linarith
  four S h := by rw [w6_val _ 70 ((w6n_bounds S).2.2.2 h)]; norm_num
  empty := by rw [w6_val _ 0 (by decide)]; norm_num

/-- External stability for the game `w6v`: player `0` has type P with `sigma > 0`, players `1`,
`2` are two-bad, players `3` and `4` have one bad triple. -/
theorem witnessTypeG : Game w6v ∧ PG.BadG w6v 0 1 2 3 4 ∧ ∃ Kh : Fin 5 → Set (Fin 5 → ℝ),
    Kh 0 = PG.Upp w6v 0 1 2 3 4 ∪ PG.Low w6v 0 1 2 3 4 ∧
    ∀ z ∈ VNM.imputations w6v, z ∉ VNM.core w6v ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core w6v ∪ ⋃ h, Kh h, VNM.Dominates w6v x z := by
  have G := w6_game
  have h5 : H5 w6v := by
    intro p q h
    have : ((∑ j ∈ Finset.univ \ {p, q}, w6n {p, q, j} : ℕ) : ℝ) ≤ 100 + 2 * w6n {p, q} := by
      exact_mod_cast w6n_h5 p q h
    rw [Nat.cast_sum] at this
    unfold Pn w6v
    rw [← Finset.sum_div]
    linarith
  have two : ∀ p q : Fin 5, p ≠ q → w6v {p, q} = 30/100 := fun p q h =>
    w6_val _ 30 ((w6n_bounds _).2.1 (Finset.card_pair h))
  have XU : ∀ h : Fin 5, ∀ U ∈ tri h, Ex w6v h U = w6v U - 60/100 + lv w6v h := by
    intro h U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  -- an upper bound of a level from the largest triple of the player
  have up : ∀ (h : Fin 5) (k : ℕ) (t : ℝ), 1/15 ≤ t → ((k:ℝ) / 100 - 40/100) / 2 ≤ t →
      (∀ x y : Fin 5, h ≠ x → h ≠ y → x ≠ y → w6n (Finset.univ \ {x, y}) ≤ k) →
      lv w6v h ≤ t := by
    intro h k t t1 t2 le
    refine lv_le h _ ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
      linarith
    · have q : (w6n (Finset.univ \ {x, y}) : ℝ) ≤ k := by
        exact_mod_cast le x y hx.symm hy.symm xy
      have q : w6v (Finset.univ \ {x, y}) ≤ k/100 := by unfold w6v; linarith
      rw [two h x hx.symm, two h y hy.symm]; linarith
  have lo : ∀ h : Fin 5, 1/15 ≤ lv w6v h := fun h => by
    refine le_trans ?_ (le_max_left _ _)
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  have arm : ∀ h j k x y : Fin 5, ∀ n : ℕ, [h, j, k, x, y].Nodup → w6n {h, j, k} = n →
      ((n:ℝ) / 100 - 40/100) / 2 ≤ lv w6v h := by
    intro h j k x y m n s
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨-, -, hx, hy⟩, -⟩ := n0
    have a := arm_le_lv (v := w6v) n
    rw [two h x hx, two h y hy, w6_val _ m s] at a
    linarith
  have l0 : lv w6v 0 = 3/40 := le_antisymm
    (up 0 55 _ (by norm_num) (by norm_num) (by decide))
    (le_trans (by norm_num) (arm 0 1 2 3 4 55 (by decide) (by decide)))
  have l1 : lv w6v 1 = 3/40 := le_antisymm
    (up 1 55 _ (by norm_num) (by norm_num) (by decide))
    (le_trans (by norm_num) (arm 1 0 2 3 4 55 (by decide) (by decide)))
  have l2 : lv w6v 2 = 3/40 := le_antisymm
    (up 2 55 _ (by norm_num) (by norm_num) (by decide))
    (le_trans (by norm_num) (arm 2 0 1 3 4 55 (by decide) (by decide)))
  have l3 : lv w6v 3 = 7/100 := le_antisymm
    (up 3 54 _ (by norm_num) (by norm_num) (by decide))
    (le_trans (by norm_num) (arm 3 0 1 2 4 54 (by decide) (by decide)))
  have l4 : lv w6v 4 = 7/100 := le_antisymm
    (up 4 54 _ (by norm_num) (by norm_num) (by decide))
    (le_trans (by norm_num) (arm 4 0 2 1 3 54 (by decide) (by decide)))
  have ub : ∀ h : Fin 5, lv w6v h ≤ 3/40 := by
    intro h
    fin_cases h <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [l0]
    · rw [l1]
    · rw [l2]
    · rw [l3]; norm_num
    · rw [l4]; norm_num
  have h1 : ∀ h : Fin 5, Arm w6v h (lv w6v h) := fun h u hu => by
    have four : w6v (Finset.univ.erase u) = 70/100 := by
      have : ∀ u : Fin 5, w6n (Finset.univ.erase u) = 70 := by decide
      exact w6_val _ 70 (this u)
    rw [two h u hu.symm, four]
    have := lo h
    norm_num
    linarith
  have badj : ∀ h : Fin 5, ∀ U ∈ tri h, 0 < Ex w6v h U →
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} := by
    intro h U hU b
    rw [XU h U hU] at b
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    have cases : ∀ U : Finset (Fin 5), U.card = 3 → w6n U = 45 ∨
        U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} := by decide
    rcases cases U hU.1.2 with q | q
    · rw [w6_val U 45 q] at b
      have := ub h
      norm_num at b
      linarith
    · exact q
  have exv : ∀ h : Fin 5, ∀ U ∈ tri h, ∀ k : ℕ, w6n U = k →
      Ex w6v h U = k / 100 - 60/100 + lv w6v h := by
    intro h U hU k s
    rw [XU h U hU, w6_val U k s]
  have mt : ∀ h x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
    fun h x y n => tri_mem h x y n
  have mem : ∀ h : Fin 5, ∀ U ∈ tri h, h ∈ U := fun h U hU => by
    simp only [tri, Finset.mem_filter] at hU
    exact hU.2
  have T0 : PG.BadG w6v 0 1 2 3 4 := by
    have e1 := exv 0 _ (mt 0 1 2 (by decide)) 55 (by decide)
    have e2 := exv 0 _ (mt 0 1 3 (by decide)) 54 (by decide)
    have e3 := exv 0 _ (mt 0 2 4 (by decide)) 54 (by decide)
    rw [l0] at e1 e2 e3
    exact ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e3]; norm_num,
      by rw [e1, e2]; norm_num, by rw [e2, e3], by rw [e1, e2, e3]; norm_num,
      fun U hU q => badj 0 U hU q⟩
  have o1 : ∀ U : Finset (Fin 5), 1 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} →
      U = {1, 0, 2} ∨ U = {1, 0, 3} := by decide
  have o2 : ∀ U : Finset (Fin 5), 2 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} →
      U = {2, 0, 1} ∨ U = {2, 0, 4} := by decide
  have o3 : ∀ U : Finset (Fin 5), 3 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} →
      U = {3, 0, 1} := by decide
  have o4 : ∀ U : Finset (Fin 5), 4 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} →
      U = {4, 0, 2} := by decide
  have T1 : TwoBad w6v 1 0 2 3 4 := by
    have e1 := exv 1 _ (mt 1 0 2 (by decide)) 55 (by decide)
    have e2 := exv 1 _ (mt 1 0 3 (by decide)) 54 (by decide)
    rw [l1] at e1 e2
    exact ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e1, e2]; norm_num,
      fun U hU q => o1 U (mem 1 U hU) (badj 1 U hU q)⟩
  have T2 : TwoBad w6v 2 0 1 4 3 := by
    have e1 := exv 2 _ (mt 2 0 1 (by decide)) 55 (by decide)
    have e2 := exv 2 _ (mt 2 0 4 (by decide)) 54 (by decide)
    rw [l2] at e1 e2
    exact ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e1, e2]; norm_num,
      fun U hU q => o2 U (mem 2 U hU) (badj 2 U hU q)⟩
  have T3 : TypeA w6v 3 0 1 2 4 := by
    have e1 := exv 3 _ (mt 3 0 1 (by decide)) 54 (by decide)
    rw [l3] at e1
    exact ⟨by decide, by rw [e1]; norm_num, fun U hU q => o3 U (mem 3 U hU) (badj 3 U hU q)⟩
  have T4 : TypeA w6v 4 0 2 1 3 := by
    have e1 := exv 4 _ (mt 4 0 2 (by decide)) 54 (by decide)
    rw [l4] at e1
    exact ⟨by decide, by rw [e1]; norm_num, fun U hU q => o4 U (mem 4 U hU) (badj 4 U hU q)⟩
  refine ⟨G, T0, ![PG.Upp w6v 0 1 2 3 4 ∪ PG.Low w6v 0 1 2 3 4, K2 w6v 1 0 2 3 4,
    K2 w6v 2 0 1 4 3, ArmA w6v 3 0 1 2 4, ArmA w6v 4 0 2 1 3], rfl,
    external_of_props G h5 _ fun h => ?_⟩
  fin_cases h
  · exact PG.props_G G T0 (h1 0)
  · exact propsTwo G T1 (h1 1)
  · exact propsTwo G T2 (h1 2)
  · exact propsA G T3 (h1 3)
  · exact propsA G T4 (h1 4)

#print axioms PG.core_L
#print axioms PG.props_G
#print axioms witnessTypeG

end VNM.Tops
