import TypeW5

/-!
# Type D (`E >= 0`): the lower pieces and (L) (THEOREM-H5 draft 6, [82.1], [82.2], [82.6])

`p, q, r` are the partners `c, b, a` of [21]; `dq = Delta - e2 <= dr = Delta - e3`, `c0 = E / 2`.
A lower point of depth `m` (`x_h = l - m`) has `x_d = w_d - l` and the excesses `s_p, s_q, s_r` of
the three triples, with sum `E + m`.

* `InD`: the pieces of [82.2] for type D, cases A and B.
* `core_L`: the case analysis of [82.6], as a statement about real numbers only.
* `propsD`: `W` and the lower pieces have (L), (B1), (B2), (B3).
* `witnessD`: external stability for a game in which the player `0` has type D.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace D3

/-- The pieces of type D: depth `m` and the excesses `(sp, sq, sr)`. -/
def InD (c dq dr m sp sq sr : ℝ) : Prop :=
  0 ≤ m ∧
  -- Bp
  ((sp = m ∧ sq = c ∧ sr = c ∧ ((dr ≤ c + dq ∧ m ≤ c + dr) ∨ (c + dq < dr ∧ m ≤ c + dq))) ∨
  -- Vq
  (sp = c + m - sq / 2 ∧ sr = c - sq / 2 ∧ m ≤ dq ∧ m - dq ≤ sq ∧ sq ≤ 0) ∨
  -- Vr
  (sp = c + m - sr / 2 ∧ sq = c - sr / 2 ∧ m ≤ dr ∧ m - dr ≤ sr ∧ sr ≤ 0 ∧
    sr ≤ 2 * (c + dq - m)) ∨
  -- G
  (sp = c + m ∧ sq = 0 ∧ sr = c ∧ dq ≤ m ∧ m ≤ c + dq ∧ m ≤ dr) ∨
  -- case A: C, Br, Tr
  (dr ≤ c + dq ∧ sp = c + dr ∧ sq = m - dr ∧ sr = c ∧ dr ≤ m ∧ m ≤ c + dq) ∨
  (dr ≤ c + dq ∧ sp = c + dr ∧ sq = c ∧ sr = m - dr ∧ dr ≤ m ∧ m ≤ c + dr) ∨
  (dr ≤ c + dq ∧ sp = (2 * c + m - dr) / 3 + dr ∧ sq = (2 * c + m - dr) / 3 ∧
    sr = (2 * c + m - dr) / 3 ∧ c + dr ≤ m) ∨
  -- case B: N, Q, R, Tr
  (c + dq < dr ∧ sp = c + (c + dq) - sr ∧ sq = m - dq ∧ c + dq ≤ m ∧ 2 * (c + dq - m) ≤ sr ∧
    m - dr ≤ sr ∧ sr ≤ 0 ∧ sr ≤ c + (c + dq) - m) ∨
  (c + dq < dr ∧ sp = c + dq ∧ sq = m - dq ∧ sr = c ∧ c + dq ≤ m ∧ m ≤ c + (c + dq)) ∨
  (c + dq < dr ∧ dr ≤ c + (c + dq) ∧ sp = c + (c + dq) ∧ sq = m - dq ∧ sr = 0 ∧ c + dq ≤ m) ∨
  (c + dq < dr ∧ c + (c + dq) < dr ∧ sp = (2 * c + dq + dr + m) / 3 ∧
    sq = (2 * c + dq + dr + m) / 3 - dq ∧ sr = (2 * c + dq + dr + m) / 3 - dr ∧
    (2 * c + dq + dr) / 2 ≤ m))

theorem InD.sum {c dq dr m sp sq sr : ℝ} (c0 : 0 ≤ c) (q0 : 0 ≤ dq) (qr : dq ≤ dr)
    (h : InD c dq dr m sp sq sr) :
    sp + sq + sr = 2 * c + m ∧ 0 ≤ sp ∧ 0 ≤ sq + dq ∧ 0 ≤ sr + dr := by
  obtain ⟨m0, h⟩ := h
  rcases h with ⟨a, b, d, -⟩ | ⟨a, b, d, e, f⟩ | ⟨a, b, d, e, f, g⟩ | ⟨a, b, d, e, f, g⟩ |
    ⟨k, a, b, d, e, f⟩ | ⟨k, a, b, d, e, f⟩ | ⟨k, a, b, d, e⟩ | ⟨k, a, b, d, e, f, g, i⟩ |
    ⟨k, a, b, d, e, f⟩ | ⟨k, j, a, b, d, e⟩ | ⟨k, j, a, b, d, e⟩
  all_goals
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- No point of the pieces of depth below `b` dominates the target `(tp, tq, tr)`. -/
structure Free (c dq dr b tp tq tr : ℝ) : Prop where
  pq : ∀ m sp sq sr, InD c dq dr m sp sq sr → m < b → tp < sp → tq < sq → 0 ≤ sr → False
  pr : ∀ m sp sq sr, InD c dq dr m sp sq sr → m < b → tp < sp → tr < sr → 0 ≤ sq → False
  qr : ∀ m sp sq sr, InD c dq dr m sp sq sr → m < b → tq < sq → tr < sr → 0 ≤ sp → False
  hp : ∀ m sp sq sr, InD c dq dr m sp sq sr → m < b → tp < sp → sp ≤ m → False
  hq : ∀ m sp sq sr, InD c dq dr m sp sq sr → m < b → tq < sq → sq + dq ≤ m → False
  hr : ∀ m sp sq sr, InD c dq dr m sp sq sr → m < b → tr < sr → sr + dr ≤ m → False

/-- A depth below `b` above finitely many bounds. -/
theorem near {b l1 l2 l3 : ℝ} (h1 : l1 < b) (h2 : l2 < b) (h3 : l3 < b) :
    ∃ m, l1 < m ∧ l2 < m ∧ l3 < m ∧ m < b := by
  obtain ⟨m, a, d⟩ := exists_between (max_lt h1 (max_lt h2 h3))
  exact ⟨m, (le_max_left _ _).trans_lt a, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt a,
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt a, d⟩

/-- A lower bound from points of every depth near `b`. -/
theorem atLeast {t b lo : ℝ} (f : ℝ → ℝ) (lb : lo < b)
    (h : ∀ m, lo < m → m < b → f m ≤ t) (a k : ℝ) (k0 : 0 ≤ k) (fm : ∀ m, f m = a + k * m) :
    f b ≤ t := by
  by_contra c
  have c := not_le.1 c
  rw [fm] at c
  obtain ⟨m, m1, m2⟩ := exists_between (show max lo (b - (a + k * b - t) / (k + 1)) < b from
    max_lt lb (by
      have : 0 < (a + k * b - t) / (k + 1) := div_pos (by linarith) (by linarith)
      linarith))
  have x := h m ((le_max_left _ _).trans_lt m1) m2
  rw [fm] at x
  have y := (le_max_right _ _).trans_lt m1
  have e : (a + k * b - t) / (k + 1) * (k + 1) = a + k * b - t :=
    div_mul_cancel₀ _ (by linarith)
  have z : k * (b - m) ≤ (k + 1) * ((a + k * b - t) / (k + 1)) - (b - m) := by
    have : k * (b - m) ≤ k * ((a + k * b - t) / (k + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) k0
    nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
/-- [82.6] for type D: a target with sum at most `E + b` that no piece of depth below `b` dominates
is itself a piece of depth `b`. -/
theorem core_L {c dq dr b tp tq tr : ℝ} (c0 : 0 ≤ c) (q0 : 0 ≤ dq) (qr : dq ≤ dr) (b0 : 0 < b)
    (le : tp + tq + tr ≤ 2 * c + b) (F : Free c dq dr b tp tq tr) :
    InD c dq dr b tp tq tr ∧ tp + tq + tr = 2 * c + b := by
  have done : ∀ sp sq sr, InD c dq dr b sp sq sr → tp = sp → tq = sq → tr = sr →
      InD c dq dr b tp tq tr ∧ tp + tq + tr = 2 * c + b := by
    intro sp sq sr h e1 e2 e3
    rw [e1, e2, e3]
    exact ⟨h, (h.sum c0 q0 qr).1⟩
  -- Bp through `hp`, up to its range
  have lowp : ∀ B : ℝ, ((dr ≤ c + dq ∧ B ≤ c + dr) ∨ (c + dq < dr ∧ B ≤ c + dq)) → 0 < B →
      B ≤ b → B ≤ tp := by
    intro B r B0 Bb
    by_contra n
    obtain ⟨m, a1, a2, -, a3⟩ := near (b := B) (l1 := tp) (l2 := 0) (l3 := 0)
      (not_le.1 n) B0 B0
    exact F.hp m m c c ⟨by linarith, Or.inl ⟨rfl, rfl, rfl, by
      rcases r with ⟨k, j⟩ | ⟨k, j⟩
      · exact Or.inl ⟨k, by linarith⟩
      · exact Or.inr ⟨k, by linarith⟩⟩⟩ (by linarith) a1 le_rfl
  -- Bp through `hqr`
  have bp : ∀ m : ℝ, 0 ≤ m → m < b → m ≤ c + dq → tq < c → tr < c → False := by
    intro m m0 mb md h1 h2
    refine F.qr m m c c ⟨m0, Or.inl ⟨rfl, rfl, rfl, ?_⟩⟩ mb h1 h2 m0
    rcases le_or_gt dr (c + dq) with k | k
    · exact Or.inl ⟨k, by linarith⟩
    · exact Or.inr ⟨k, md⟩
  -- the two-interval argument with Vr, `tq >= c`, `tr < 0`
  have vr : b ≤ dr → b ≤ c + dq → b - dr ≤ tr → b ≤ tp → c ≤ tq → tr < 0 →
      InD c dq dr b tp tq tr ∧ tp + tq + tr = 2 * c + b := by
    intro bd bq lr lp hq hr
    by_cases h1 : tr < 2 * (c - tq)
    · exfalso
      obtain ⟨a, a1, a2⟩ := exists_between h1
      exact F.qr 0 (c + 0 - a / 2) (c - a / 2) a ⟨le_rfl, Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, by linarith, by linarith, by linarith, by linarith⟩))⟩ b0 (by linarith) a1
        (by linarith)
    by_cases h2 : tr < 2 * (c + b - tp) ∧ tr < 2 * (c + dq - b)
    swap
    · have h2' : 2 * (c + b - tp) ≤ tr := by
        by_contra n
        have n := not_le.1 n
        exact h2 ⟨n, by linarith [not_lt.1 h1]⟩
      refine done (c + b - tr / 2) (c - tr / 2) tr ⟨b0.le, Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, bd, lr, hr.le, by linarith⟩))⟩ ?_ ?_ rfl <;> linarith [not_lt.1 h1]
    exfalso
    obtain ⟨a, a1, a2⟩ := exists_between (lt_min (lt_min h2.1 h2.2) hr)
    have u1 := a2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have u2 := a2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have u3 := a2.trans_le (min_le_right _ _)
    obtain ⟨m, m1, m2, -, m3⟩ := near (b := b) (l1 := tp - c + a / 2) (l2 := 0) (l3 := 0)
      (by linarith) b0 b0
    exact F.pr m (c + m - a / 2) (c - a / 2) a ⟨m2.le, Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, by linarith, by linarith, u3.le, by linarith⟩))⟩ m3 (by linarith) a1
      (by linarith)
  rcases le_or_gt b dq with s1 | s1
  · -- `b <= dq`
    have bd : b ≤ dr := by linarith
    have bq : b ≤ c + dq := by linarith
    have lp : b ≤ tp := lowp b (by
      rcases le_or_gt dr (c + dq) with k | k
      · exact Or.inl ⟨k, by linarith⟩
      · exact Or.inr ⟨k, bq⟩) b0 le_rfl
    have lq : b - dq ≤ tq := atLeast (fun m => m - dq) (lo := 0) b0 (fun m m1 m2 => by
      by_contra n
      exact F.hq m (c + m - (m - dq) / 2) (m - dq) (c - (m - dq) / 2) ⟨m1.le, Or.inr (Or.inl
        ⟨rfl, rfl, by linarith, le_rfl, by linarith⟩)⟩ m2 (not_le.1 n) (by linarith)) (-dq) 1
      zero_le_one (fun m => by ring)
    have lr : b - dr ≤ tr := atLeast (fun m => m - dr) (lo := 0) b0 (fun m m1 m2 => by
      by_contra n
      exact F.hr m (c + m - (m - dr) / 2) (c - (m - dr) / 2) (m - dr) ⟨m1.le, Or.inr (Or.inr
        (Or.inl ⟨rfl, rfl, by linarith, le_rfl, by linarith, by linarith⟩))⟩ m2 (not_le.1 n)
        (by linarith)) (-dr) 1 zero_le_one (fun m => by ring)
    by_cases A : tq < c ∧ tr < c
    · exact (bp 0 le_rfl b0 (by linarith) A.1 A.2).elim
    rcases le_or_gt c tr with hr | hr
    · rcases le_or_gt 0 tq with hq | hq
      · have q1 : tq ≤ c := by linarith
        have p1 : tp ≤ c + b := by linarith
        by_cases g : tp < c + b ∧ tq < c
        · exfalso
          obtain ⟨m, m1, m2, -, m3⟩ := near (b := b) (l1 := tp - c) (l2 := 0) (l3 := 0)
            (by linarith [g.1]) b0 b0
          exact F.pq m (c + m - 0 / 2) (c - 0 / 2) 0 ⟨m2.le, Or.inr (Or.inr (Or.inl
            ⟨rfl, rfl, by linarith, by linarith, le_rfl, by linarith⟩))⟩ m3 (by linarith)
            (by linarith [g.2]) le_rfl
        · rcases lt_or_ge tq c with g2 | g2
          · have p2 : c + b ≤ tp := not_lt.1 fun n => g ⟨n, g2⟩
            refine done (c + b - 0 / 2) 0 (c - 0 / 2) ⟨b0.le, Or.inr (Or.inl
              ⟨rfl, rfl, s1, by linarith, le_rfl⟩)⟩ ?_ ?_ ?_ <;> linarith
          · refine done b c c ⟨b0.le, Or.inl ⟨rfl, rfl, rfl, by
              rcases le_or_gt dr (c + dq) with k | k
              · exact Or.inl ⟨k, by linarith⟩
              · exact Or.inr ⟨k, bq⟩⟩⟩ ?_ ?_ ?_ <;> linarith
      · -- `tq < 0`: Vq
        by_cases h1 : tq < 2 * (c - tr)
        · exfalso
          obtain ⟨a, a1, a2⟩ := exists_between h1
          exact F.qr 0 (c + 0 - a / 2) a (c - a / 2) ⟨le_rfl, Or.inr (Or.inl
            ⟨rfl, rfl, by linarith, by linarith, by linarith⟩)⟩ b0 a1 (by linarith) (by linarith)
        by_cases h2 : tq < 2 * (c + b - tp)
        swap
        · refine done (c + b - tq / 2) tq (c - tq / 2) ⟨b0.le, Or.inr (Or.inl
            ⟨rfl, rfl, s1, lq, hq.le⟩)⟩ ?_ rfl ?_ <;> linarith [not_lt.1 h1, not_lt.1 h2]
        exfalso
        obtain ⟨a, a1, a2⟩ := exists_between (lt_min h2 hq)
        have u1 := a2.trans_le (min_le_left _ _)
        have u3 := a2.trans_le (min_le_right _ _)
        obtain ⟨m, m1, m2, -, m3⟩ := near (b := b) (l1 := tp - c + a / 2) (l2 := 0) (l3 := 0)
          (by linarith) b0 b0
        exact F.pq m (c + m - a / 2) a (c - a / 2) ⟨m2.le, Or.inr (Or.inl
          ⟨rfl, rfl, by linarith, by linarith, u3.le⟩)⟩ m3 (by linarith) a1 (by linarith)
    · have hq : c ≤ tq := not_lt.1 fun n => A ⟨n, hr⟩
      rcases lt_or_ge tr 0 with hr0 | hr0
      · exact vr bd bq lr lp hq hr0
      have p1 : tp + tr ≤ c + b := by linarith
      by_cases g : tp < c + b
      · exfalso
        obtain ⟨m, m1, m2, -, m3⟩ := near (b := b) (l1 := tp - c) (l2 := 0) (l3 := 0)
          (by linarith) b0 b0
        exact F.pr m (c + m - 0 / 2) 0 (c - 0 / 2) ⟨m2.le, Or.inr (Or.inl
          ⟨rfl, rfl, by linarith, by linarith, le_rfl⟩)⟩ m3 (by linarith) (by linarith) le_rfl
      · refine done (c + b - 0 / 2) (c - 0 / 2) 0 ⟨b0.le, Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, bd, by linarith, le_rfl, by linarith⟩))⟩ ?_ ?_ ?_ <;> linarith
  rcases le_or_gt b (c + dq) with s2 | s2
  · rcases le_or_gt b dr with s3 | s3
    · -- `dq < b <= min (c + dq) dr`
      have lp : b ≤ tp := lowp b (by
        rcases le_or_gt dr (c + dq) with k | k
        · exact Or.inl ⟨k, by linarith⟩
        · exact Or.inr ⟨k, s2⟩) b0 le_rfl
      have lq : 0 ≤ tq := by
        by_contra n
        obtain ⟨m, m1, -, -, m3⟩ := near (b := b) (l1 := dq) (l2 := dq) (l3 := dq) s1 s1 s1
        exact F.hq m (c + m) 0 c ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, rfl, m1.le, by linarith, by linarith⟩)))⟩ m3 (not_le.1 n) (by linarith)
      have lr : b - dr ≤ tr := atLeast (fun m => m - dr) (lo := 0) b0 (fun m m1 m2 => by
        by_contra n
        exact F.hr m (c + m - (m - dr) / 2) (c - (m - dr) / 2) (m - dr) ⟨m1.le, Or.inr (Or.inr
          (Or.inl ⟨rfl, rfl, by linarith, le_rfl, by linarith, by linarith⟩))⟩ m2 (not_le.1 n)
          (by linarith)) (-dr) 1 zero_le_one (fun m => by ring)
      by_cases A : tq < c ∧ tr < c
      · exact (bp 0 le_rfl b0 (by linarith) A.1 A.2).elim
      rcases le_or_gt c tq with hq | hq
      · rcases lt_or_ge tr 0 with hr0 | hr0
        · exact vr s3 s2 lr lp hq hr0
        have p1 : tp + tr ≤ c + b := by linarith
        by_cases g : tp < c + b ∧ tr < c
        · exfalso
          obtain ⟨m, m1, m2, -, m3⟩ := near (b := b) (l1 := tp - c) (l2 := dq) (l3 := 0)
            (by linarith [g.1]) s1 b0
          exact F.pr m (c + m) 0 c ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, rfl, rfl, m2.le, by linarith, by linarith⟩)))⟩ m3 (by linarith) g.2 le_rfl
        rcases lt_or_ge tr c with g2 | g2
        · have p2 : c + b ≤ tp := not_lt.1 fun n => g ⟨n, g2⟩
          refine done (c + b - 0 / 2) (c - 0 / 2) 0 ⟨b0.le, Or.inr (Or.inr (Or.inl
            ⟨rfl, rfl, s3, by linarith, le_rfl, by linarith⟩))⟩ ?_ ?_ ?_ <;> linarith
        · refine done b c c ⟨b0.le, Or.inl ⟨rfl, rfl, rfl, by
            rcases le_or_gt dr (c + dq) with k | k
            · exact Or.inl ⟨k, by linarith⟩
            · exact Or.inr ⟨k, s2⟩⟩⟩ ?_ ?_ ?_ <;> linarith
      · have hr : c ≤ tr := not_lt.1 fun n => A ⟨hq, n⟩
        have p1 : tp + tq ≤ c + b := by linarith
        by_cases g : tp < c + b
        · exfalso
          obtain ⟨m, m1, m2, -, m3⟩ := near (b := b) (l1 := tp - c) (l2 := 0) (l3 := 0)
            (by linarith) b0 b0
          exact F.pq m (c + m - 0 / 2) (c - 0 / 2) 0 ⟨m2.le, Or.inr (Or.inr (Or.inl
            ⟨rfl, rfl, by linarith, by linarith, le_rfl, by linarith⟩))⟩ m3 (by linarith)
            (by linarith) le_rfl
        · refine done (c + b) 0 c ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, rfl, rfl, s1.le, s2, s3⟩)))⟩ ?_ ?_ ?_ <;> linarith
    · -- case A, `dr < b <= c + dq`
      have kA : dr ≤ c + dq := by linarith
      have lp : b ≤ tp := lowp b (Or.inl ⟨kA, by linarith⟩) b0 le_rfl
      have lq : b - dr ≤ tq := atLeast (fun m => m - dr) (lo := dr) s3 (fun m m1 m2 => by
        by_contra n
        exact F.hq m (c + dr) (m - dr) c ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨kA, rfl, rfl, rfl, m1.le, by linarith⟩))))⟩ m2 (not_le.1 n) (by linarith)) (-dr) 1
        zero_le_one (fun m => by ring)
      have lr : b - dr ≤ tr := atLeast (fun m => m - dr) (lo := dr) s3 (fun m m1 m2 => by
        by_contra n
        exact F.hr m (c + dr) c (m - dr) ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨kA, rfl, rfl, rfl, m1.le, by linarith⟩)))))⟩ m2 (not_le.1 n) (by linarith))
        (-dr) 1 zero_le_one (fun m => by ring)
      by_cases A : tq < c ∧ tr < c
      · exact (bp 0 le_rfl b0 (by linarith) A.1 A.2).elim
      have bpB : b ≤ c + dr := by linarith
      rcases le_or_gt c tq with hq | hq
      · have p1 : tp ≤ c + dr := by linarith
        by_cases g : tp < c + dr ∧ tr < c
        · exfalso
          obtain ⟨m, m1, -, -, m3⟩ := near (b := b) (l1 := dr) (l2 := dr) (l3 := dr) s3 s3 s3
          exact F.pr m (c + dr) (m - dr) c ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨kA, rfl, rfl, rfl, m1.le, by linarith⟩))))⟩ m3 g.1 g.2 (by linarith)
        rcases lt_or_ge tr c with g2 | g2
        · have p2 : c + dr ≤ tp := not_lt.1 fun n => g ⟨n, g2⟩
          refine done (c + dr) c (b - dr) ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨kA, rfl, rfl, rfl, s3.le, bpB⟩)))))⟩ ?_ ?_ ?_ <;> linarith
        · refine done b c c ⟨b0.le, Or.inl ⟨rfl, rfl, rfl, Or.inl ⟨kA, bpB⟩⟩⟩ ?_ ?_ ?_ <;>
            linarith
      · have hr : c ≤ tr := not_lt.1 fun n => A ⟨hq, n⟩
        have p1 : tp ≤ c + dr := by linarith
        by_cases g : tp < c + dr
        · exfalso
          obtain ⟨m, m1, -, -, m3⟩ := near (b := b) (l1 := dr) (l2 := dr) (l3 := dr) s3 s3 s3
          exact F.pq m (c + dr) c (m - dr) ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨kA, rfl, rfl, rfl, m1.le, by linarith⟩)))))⟩ m3 g hq (by linarith)
        · refine done (c + dr) (b - dr) c ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨kA, rfl, rfl, rfl, s3.le, s2⟩))))⟩ ?_ ?_ ?_ <;> linarith
  -- `c + dq < b`
  rcases le_or_gt dr (c + dq) with kA | kB
  · rcases le_or_gt b (c + dr) with s4 | s4
    · -- case A, `c + dq < b <= c + dr`
      have lp : b ≤ tp := lowp b (Or.inl ⟨kA, s4⟩) b0 le_rfl
      have d1 : dr < b := by linarith
      have lr : b - dr ≤ tr := atLeast (fun m => m - dr) (lo := dr) d1 (fun m m1 m2 => by
        by_contra n
        exact F.hr m (c + dr) c (m - dr) ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨kA, rfl, rfl, rfl, m1.le, by linarith⟩)))))⟩ m2 (not_le.1 n) (by linarith))
        (-dr) 1 zero_le_one (fun m => by ring)
      have hq : c ≤ tq := by
        by_contra n
        obtain ⟨m, m1, m2, -, m3⟩ := near (b := b) (l1 := dr) (l2 := c + dq) (l3 := dr) d1 s2 d1
        exact F.hq m (c + dr) c (m - dr) ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨kA, rfl, rfl, rfl, m1.le, by linarith⟩)))))⟩ m3 (not_le.1 n) (by linarith)
      have p1 : tp ≤ c + dr := by linarith
      by_cases g : tp < c + dr ∧ tr < c
      · exfalso
        obtain ⟨m, m1, m2, -, m3⟩ := near (b := c + dq) (l1 := dr - (c + dq - dr) - 1)
          (l2 := dr - 1) (l3 := 0) (by linarith) (by linarith) (by linarith)
        exact F.pr (c + dq) (c + dr) (c + dq - dr) c ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨kA, rfl, rfl, rfl, kA, le_rfl⟩))))⟩ s2 g.1 g.2 (by linarith)
      rcases lt_or_ge tr c with g2 | g2
      · have p2 : c + dr ≤ tp := not_lt.1 fun n => g ⟨n, g2⟩
        refine done (c + dr) c (b - dr) ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨kA, rfl, rfl, rfl, d1.le, s4⟩)))))⟩ ?_ ?_ ?_ <;> linarith
      · refine done b c c ⟨b0.le, Or.inl ⟨rfl, rfl, rfl, Or.inl ⟨kA, s4⟩⟩⟩ ?_ ?_ ?_ <;>
          linarith
    · -- case A, `b > c + dr`
      have tr' : ∀ m, c + dr < m → m < b →
          InD c dq dr m ((2 * c + m - dr) / 3 + dr) ((2 * c + m - dr) / 3)
            ((2 * c + m - dr) / 3) := fun m m1 _ =>
        ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨kA, rfl, rfl, rfl, m1.le⟩))))))⟩
      have lp : (2 * c + b - dr) / 3 + dr ≤ tp := atLeast (fun m => (2 * c + m - dr) / 3 + dr)
        (lo := c + dr) s4 (fun m m1 m2 => by
          by_contra n
          exact F.hp m _ _ _ (tr' m m1 m2) m2 (not_le.1 n) (by linarith))
        ((2 * c - dr) / 3 + dr) (1 / 3) (by norm_num) (fun m => by ring)
      have lq : (2 * c + b - dr) / 3 ≤ tq := atLeast (fun m => (2 * c + m - dr) / 3)
        (lo := c + dr) s4 (fun m m1 m2 => by
          by_contra n
          exact F.hq m _ _ _ (tr' m m1 m2) m2 (not_le.1 n) (by linarith))
        ((2 * c - dr) / 3) (1 / 3) (by norm_num) (fun m => by ring)
      have lr : (2 * c + b - dr) / 3 ≤ tr := atLeast (fun m => (2 * c + m - dr) / 3)
        (lo := c + dr) s4 (fun m m1 m2 => by
          by_contra n
          exact F.hr m _ _ _ (tr' m m1 m2) m2 (not_le.1 n) (by linarith))
        ((2 * c - dr) / 3) (1 / 3) (by norm_num) (fun m => by ring)
      refine done _ _ _ ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨kA, rfl, rfl, rfl, s4.le⟩))))))⟩ ?_ ?_ ?_ <;> linarith
  -- case B, `c + dq < b`
  rcases le_or_gt b (c + (c + dq)) with s5 | s5
  · -- `c + dq < b <= c + (c + dq)`
    have lp : c + dq ≤ tp := lowp (c + dq) (Or.inr ⟨kB, le_rfl⟩) (by linarith) s2.le
    have lq : b - dq ≤ tq := atLeast (fun m => m - dq) (lo := c + dq) s2 (fun m m1 m2 => by
      by_contra n
      exact F.hq m (c + dq) (m - dq) c ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨kB, rfl, rfl, rfl, m1.le, by linarith⟩))))))))⟩ m2
        (not_le.1 n) (by linarith)) (-dq) 1 zero_le_one (fun m => by ring)
    -- `M_r`
    have vrB : ∀ m, 0 < m → m ≤ dr → 3 * m ≤ 2 * (c + dq) + dr → m < b → m - dr ≤ tr := by
      intro m m0 md m3 mb
      by_contra n
      exact F.hr m (c + m - (m - dr) / 2) (c - (m - dr) / 2) (m - dr) ⟨m0.le, Or.inr (Or.inr
        (Or.inl ⟨rfl, rfl, md, le_rfl, by linarith, by linarith⟩))⟩ mb (not_le.1 n) (by linarith)
    have nB : ∀ m, c + dq ≤ m → m ≤ dr → 2 * (c + dq) + dr ≤ 3 * m →
        2 * m ≤ c + (c + dq) + dr → m < b → m - dr ≤ tr := by
      intro m m0 md m3 m4 mb
      by_contra n
      exact F.hr m (c + (c + dq) - (m - dr)) (m - dq) (m - dr) ⟨by linarith, Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨kB, rfl, rfl, m0, by linarith, le_rfl,
          by linarith, by linarith⟩))))))) ⟩ mb (not_le.1 n) (by linarith)
    have lr : min b dr - dr ≤ tr := by
      have key : ∀ m, 0 < m → m < min b dr → m - dr ≤ tr := by
        intro m m0 mm
        have mb := mm.trans_le (min_le_left _ _)
        have md := (mm.trans_le (min_le_right _ _)).le
        rcases le_or_gt (3 * m) (2 * (c + dq) + dr) with k | k
        · exact vrB m m0 md k mb
        rcases le_or_gt (2 * m) (c + (c + dq) + dr) with j | j
        · exact nB m (by linarith) md k.le j mb
        · linarith
      exact atLeast (fun m => m - dr) (lo := 0) (lt_min b0 (by linarith)) key (-dr) 1
        zero_le_one (fun m => by ring)
    have pr1 : tp + tr ≤ c + (c + dq) := by linarith
    rcases le_or_gt 0 tr with r0 | r0
    · rcases lt_or_ge tr c with r1 | r1
      · by_cases g : tp < c + (c + dq)
        · exfalso
          exact F.pr (c + dq) (c + (c + dq)) 0 c ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by ring, rfl, rfl, by linarith, le_rfl, kB.le⟩)))⟩ s2 g r1 le_rfl
        have e1 : tp = c + (c + dq) := by linarith
        have e3 : tr = 0 := by linarith
        have e2 : tq = b - dq := by linarith
        rcases le_or_gt dr (c + (c + dq)) with k | k
        · exact done (c + (c + dq)) (b - dq) 0 ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨kB, k, rfl, rfl, rfl, s2.le⟩))))))))) ⟩
            e1 e2 e3
        · refine done (c + (c + dq) - 0) (b - dq) 0 ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl ⟨kB, rfl, rfl, s2.le, by linarith, by linarith, le_rfl,
              by linarith⟩))))))) ⟩ (by linarith) e2 e3
      · refine done (c + dq) (b - dq) c ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨kB, rfl, rfl, rfl, s2.le, s5⟩))))))))⟩ ?_ ?_ ?_ <;> linarith
    have bd : b ≤ dr := by
      by_contra n
      rw [min_eq_right (not_le.1 n).le] at lr
      linarith
    rw [min_eq_left bd] at lr
    rcases le_or_gt (2 * (c + dq - b)) tr with r2 | r2
    · -- N
      by_cases g : tp + tr < c + (c + dq)
      · exfalso
        obtain ⟨a, a1, a2⟩ := exists_between (lt_min (show tr < c + (c + dq) - tp by linarith) r0)
        have u1 := a2.trans_le (min_le_left _ _)
        have u2 := a2.trans_le (min_le_right _ _)
        obtain ⟨m, m1, m2, m4, m3⟩ := near (b := b) (l1 := c + dq - a / 2) (l2 := c + dq)
          (l3 := dq) (by linarith) s2 (by linarith)
        exact F.pr m (c + (c + dq) - a) (m - dq) a ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨kB, rfl, rfl, m2.le, by linarith, by linarith, u2.le,
            by linarith⟩))))))) ⟩ m3 (by linarith) a1 (by linarith)
      · refine done (c + (c + dq) - tr) (b - dq) tr ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨kB, rfl, rfl, s2.le, r2, lr, r0.le, by linarith⟩))))))) ⟩
          ?_ ?_ rfl <;> linarith
    · -- Vr
      by_cases h1 : tr < 2 * (c - tq)
      · exfalso
        obtain ⟨a, a1, a2⟩ := exists_between h1
        exact F.qr 0 (c + 0 - a / 2) (c - a / 2) a ⟨le_rfl, Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, by linarith, by linarith, by linarith, by linarith⟩))⟩ b0 (by linarith) a1
          (by linarith)
      by_cases h2 : tr < 2 * (c + b - tp)
      swap
      · refine done (c + b - tr / 2) (c - tr / 2) tr ⟨b0.le, Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, bd, lr, r0.le, r2.le⟩))⟩ ?_ ?_ rfl <;>
          linarith [not_lt.1 h1, not_lt.1 h2]
      exfalso
      obtain ⟨a, a1, a2⟩ := exists_between (lt_min h2 r2)
      have u1 := a2.trans_le (min_le_left _ _)
      have u2 := a2.trans_le (min_le_right _ _)
      obtain ⟨m, m1, m2, -, m3⟩ := near (b := b) (l1 := tp - c + a / 2) (l2 := 0) (l3 := 0)
        (by linarith) b0 b0
      exact F.pr m (c + m - a / 2) (c - a / 2) a ⟨m2.le, Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, by linarith, by linarith, by linarith, by linarith⟩))⟩ m3 (by linarith) a1
        (by linarith)
  -- case B, `b > c + (c + dq)`
  rcases le_or_gt dr (c + (c + dq)) with k | k
  · have rR : ∀ m, c + (c + dq) < m → InD c dq dr m (c + (c + dq)) (m - dq) 0 := fun m m1 =>
      ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨kB, k, rfl, rfl, rfl, by linarith⟩))))))))) ⟩
    have lp : c + (c + dq) ≤ tp := by
      by_contra n
      obtain ⟨m, m1, -, -, m3⟩ := near (b := b) (l1 := c + (c + dq)) (l2 := c + (c + dq))
        (l3 := c + (c + dq)) s5 s5 s5
      exact F.hp m _ _ _ (rR m m1) m3 (not_le.1 n) m1.le
    have lq : b - dq ≤ tq := atLeast (fun m => m - dq) (lo := c + (c + dq)) s5 (fun m m1 m2 => by
      by_contra n
      exact F.hq m _ _ _ (rR m m1) m2 (not_le.1 n) (by linarith)) (-dq) 1 zero_le_one
      (fun m => by ring)
    have lr : 0 ≤ tr := by
      by_contra n
      obtain ⟨m, m1, -, -, m3⟩ := near (b := b) (l1 := c + (c + dq)) (l2 := c + (c + dq))
        (l3 := c + (c + dq)) s5 s5 s5
      exact F.hr m _ _ _ (rR m m1) m3 (not_le.1 n) (by linarith)
    refine done (c + (c + dq)) (b - dq) 0 ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨kB, k, rfl, rfl, rfl, by linarith⟩))))))))) ⟩
      ?_ ?_ ?_ <;> linarith
  rcases le_or_gt b ((2 * c + dq + dr) / 2) with s6 | s6
  · have bd : b ≤ dr := by linarith
    have nR : ∀ m, c + (c + dq) < m → m < b →
        InD c dq dr m (c + (c + dq) - (c + (c + dq) - m)) (m - dq) (c + (c + dq) - m) := by
      intro m m1 m2
      exact ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨kB, rfl, rfl, by linarith, by linarith, by linarith, by linarith, by linarith⟩))))))) ⟩
    have rr : ∀ m, c + (c + dq) < m → m < b → tr < m - dr → False := by
      intro m m1 m2 n
      rcases le_or_gt (3 * m) (2 * (c + dq) + dr) with j | j
      · exact F.hr m (c + m - (m - dr) / 2) (c - (m - dr) / 2) (m - dr) ⟨by linarith, Or.inr (Or.inr
          (Or.inl ⟨rfl, rfl, by linarith, le_rfl, by linarith, by linarith⟩))⟩ m2 n (by linarith)
      · exact F.hr m (c + (c + dq) - (m - dr)) (m - dq) (m - dr) ⟨by linarith, Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨kB, rfl, rfl, by linarith, by linarith, le_rfl,
            by linarith, by linarith⟩))))))) ⟩ m2 n (by linarith)
    have lp : b ≤ tp := atLeast (fun m => m) (lo := c + (c + dq)) s5 (fun m m1 m2 => by
      by_contra n
      exact F.hp m _ _ _ (nR m m1 m2) m2 (by linarith [not_le.1 n]) (by linarith)) 0 1
      zero_le_one (fun m => by ring)
    have lq : b - dq ≤ tq := atLeast (fun m => m - dq) (lo := c + (c + dq)) s5 (fun m m1 m2 => by
      by_contra n
      exact F.hq m _ _ _ (nR m m1 m2) m2 (not_le.1 n) (by linarith)) (-dq) 1 zero_le_one
      (fun m => by ring)
    have lr : b - dr ≤ tr := atLeast (fun m => m - dr) (lo := c + (c + dq)) s5 (fun m m1 m2 => by
      by_contra n
      exact rr m m1 m2 (not_le.1 n)) (-dr) 1 zero_le_one
      (fun m => by ring)
    have r0 : tr < 0 := by linarith
    rcases le_or_gt (2 * (c + dq - b)) tr with r2 | r2
    · by_cases g : tp + tr < c + (c + dq)
      · exfalso
        obtain ⟨a, a1, a2⟩ := exists_between (show tr < c + (c + dq) - tp by linarith)
        obtain ⟨m, m1, m2, m4, m3⟩ := near (b := b) (l1 := c + dq - a / 2) (l2 := c + dq)
          (l3 := dq) (by linarith) s2 (by linarith)
        exact F.pr m (c + (c + dq) - a) (m - dq) a ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨kB, rfl, rfl, m2.le, by linarith, by linarith,
            by linarith, by linarith⟩))))))) ⟩ m3 (by linarith) a1 (by linarith)
      · refine done (c + (c + dq) - tr) (b - dq) tr ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨kB, rfl, rfl, s2.le, r2, lr, r0.le, by linarith⟩))))))) ⟩
          ?_ ?_ rfl <;> linarith
    · by_cases h1 : tr < 2 * (c - tq)
      · exfalso
        obtain ⟨a, a1, a2⟩ := exists_between h1
        exact F.qr 0 (c + 0 - a / 2) (c - a / 2) a ⟨le_rfl, Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, by linarith, by linarith, by linarith, by linarith⟩))⟩ b0 (by linarith) a1
          (by linarith)
      by_cases h2 : tr < 2 * (c + b - tp)
      swap
      · refine done (c + b - tr / 2) (c - tr / 2) tr ⟨b0.le, Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, bd, lr, r0.le, r2.le⟩))⟩ ?_ ?_ rfl <;>
          linarith [not_lt.1 h1, not_lt.1 h2]
      exfalso
      obtain ⟨a, a1, a2⟩ := exists_between (lt_min h2 r2)
      have u1 := a2.trans_le (min_le_left _ _)
      have u2 := a2.trans_le (min_le_right _ _)
      obtain ⟨m, m1, m2, -, m3⟩ := near (b := b) (l1 := tp - c + a / 2) (l2 := 0) (l3 := 0)
        (by linarith) b0 b0
      exact F.pr m (c + m - a / 2) (c - a / 2) a ⟨m2.le, Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, by linarith, by linarith, by linarith, by linarith⟩))⟩ m3 (by linarith) a1
        (by linarith)
  · have tT : ∀ m, (2 * c + dq + dr) / 2 < m →
        InD c dq dr m ((2 * c + dq + dr + m) / 3) ((2 * c + dq + dr + m) / 3 - dq)
          ((2 * c + dq + dr + m) / 3 - dr) := fun m m1 =>
      ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨kB, k, rfl, rfl, rfl, m1.le⟩))))))))) ⟩
    have lp : (2 * c + dq + dr + b) / 3 ≤ tp := atLeast (fun m => (2 * c + dq + dr + m) / 3)
      (lo := (2 * c + dq + dr) / 2) s6 (fun m m1 m2 => by
        by_contra n
        exact F.hp m _ _ _ (tT m m1) m2 (not_le.1 n) (by linarith))
      ((2 * c + dq + dr) / 3) (1 / 3) (by norm_num) (fun m => by ring)
    have lq : (2 * c + dq + dr + b) / 3 - dq ≤ tq :=
      atLeast (fun m => (2 * c + dq + dr + m) / 3 - dq) (lo := (2 * c + dq + dr) / 2) s6
        (fun m m1 m2 => by
          by_contra n
          exact F.hq m _ _ _ (tT m m1) m2 (not_le.1 n) (by linarith))
        ((2 * c + dq + dr) / 3 - dq) (1 / 3) (by norm_num) (fun m => by ring)
    have lr : (2 * c + dq + dr + b) / 3 - dr ≤ tr :=
      atLeast (fun m => (2 * c + dq + dr + m) / 3 - dr) (lo := (2 * c + dq + dr) / 2) s6
        (fun m m1 m2 => by
          by_contra n
          exact F.hr m _ _ _ (tT m m1) m2 (not_le.1 n) (by linarith))
        ((2 * c + dq + dr) / 3 - dr) (1 / 3) (by norm_num) (fun m => by ring)
    refine done _ _ _ ⟨b0.le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨kB, k, rfl, rfl, rfl, s6.le⟩))))))))) ⟩ ?_ ?_ ?_ <;> linarith

/-! ## The pieces in the game -/

/-- The lower pieces of type D. -/
def Low (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ ∃ m sp sq sr : ℝ, m ≤ lv v h ∧
    InD (W3.EE v h a b c / 2) (Ex v h {h, a, b} - Ex v h {h, a, c})
      (Ex v h {h, a, b} - Ex v h {h, b, c}) m sp sq sr ∧
    x h = lv v h - m ∧ x d = v {h, d} - lv v h ∧
    x c = v {h, c} - lv v h + sp ∧
    x b = v {h, b} - lv v h + (sq + (Ex v h {h, a, b} - Ex v h {h, a, c})) ∧
    x a = v {h, a} - lv v h + (sr + (Ex v h {h, a, b} - Ex v h {h, b, c}))}

theorem lower_D (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : 0 ≤ W3.EE v h a b c) (K : Set (Fin 5 → ℝ)) (sub : Low v h a b c d ⊆ K) :
    ∀ z ∈ VNM.imputations v, z ∉ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
  intro z hz zK nl
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := W3.facts H T
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  have zg : z h < lv v h := not_le.1 fun q => nl ((lev_lv h).mono q)
  have e2 := T.le1
  have e3 := T.le2
  have e30 := T.bbc
  have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  obtain ⟨c0, hc0⟩ : ∃ w, w = W3.EE v h a b c / 2 := ⟨_, rfl⟩
  obtain ⟨dq, hdq⟩ : ∃ w, w = Ex v h {h, a, b} - Ex v h {h, a, c} := ⟨_, rfl⟩
  obtain ⟨dr, hdr⟩ : ∃ w, w = Ex v h {h, a, b} - Ex v h {h, b, c} := ⟨_, rfl⟩
  have c00 : 0 ≤ c0 := by rw [hc0]; linarith
  have q0 : 0 ≤ dq := by rw [hdq]; linarith
  have qr : dq ≤ dr := by rw [hdq, hdr]; linarith
  -- a point of the pieces
  have mk : ∀ m sp sq sr : ℝ, m ≤ lv v h → InD c0 dq dr m sp sq sr →
      ∃ x ∈ Low v h a b c d, x h = lv v h - m ∧ x d = v {h, d} - lv v h ∧
        x c = v {h, c} - lv v h + sp ∧ x b = v {h, b} - lv v h + (sq + dq) ∧
        x a = v {h, a} - lv v h + (sr + dr) := by
    intro m sp sq sr mg I
    obtain ⟨tot, p0, q1, r1⟩ := I.sum c00 q0 qr
    obtain ⟨f1, f2, f3, f4, f5⟩ := pt_vals n (lv v h - m) (v {h, a} - lv v h + (sr + dr))
      (v {h, b} - lv v h + (sq + dq)) (v {h, c} - lv v h + sp) (v {h, d} - lv v h)
    refine ⟨_, ⟨imp_of H n _ ?_ ?_ ?_ ?_ ?_ ?_, m, sp, sq, sr, mg, by rw [← hc0, ← hdq, ← hdr]; exact I,
      f1, f5, f4, by rw [f3, hdq], by rw [f2, hdr]⟩, f1, f5, f4, f3, f2⟩
    · rw [f1, f2, f3, f4, f5]
      have f3' := F.f3
      have dD := F.dD
      linarith
    · rw [f1]; linarith
    · rw [f2]; linarith [F.wa, F.g1]
    · rw [f3]; linarith [F.wb, F.g1]
    · rw [f4]; linarith [F.wc, F.g1]
    · rw [f5]; linarith [F.wd, F.g1]
  have done : ∀ x ∈ Low v h a b c d, VNM.Dominates v x z →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun x m q => ⟨x, Or.inl (sub m), q⟩
  obtain ⟨bb, hbb⟩ : ∃ w, w = lv v h - z h := ⟨_, rfl⟩
  have b0 : 0 < bb := by linarith
  have bg : bb ≤ lv v h := by linarith [z0 h]
  -- the fourth partner
  by_cases u : z d < v {h, d} - lv v h
  · have I : InD c0 dq dr 0 0 c0 c0 := by
      refine ⟨le_rfl, Or.inl ⟨rfl, rfl, rfl, ?_⟩⟩
      rcases le_or_gt dr (c0 + dq) with k | k
      · exact Or.inl ⟨k, by linarith⟩
      · exact Or.inr ⟨k, by linarith⟩
    obtain ⟨x, mx, f1, f5, -⟩ := mk 0 0 c0 c0 F.g0 I
    exact done x mx (dom_pair hd (by rw [f1, f5]; linarith) (by rw [f1]; linarith)
      (by rw [f5]; exact u))
  have u := not_lt.1 u
  obtain ⟨tp, htp⟩ : ∃ w, w = z c - v {h, c} + lv v h := ⟨_, rfl⟩
  obtain ⟨tq, htq⟩ : ∃ w, w = z b - v {h, b} + lv v h - dq := ⟨_, rfl⟩
  obtain ⟨tr, htr⟩ : ∃ w, w = z a - v {h, a} + lv v h - dr := ⟨_, rfl⟩
  have total : tp + tq + tr = 2 * c0 + bb - (z d - v {h, d} + lv v h) := by
    have f3' := F.f3
    have dD := F.dD
    linarith
  have tle : tp + tq + tr ≤ 2 * c0 + bb := by linarith
  by_contra nd
  apply zK
  -- nothing dominates, so no piece point does
  have no : ∀ x ∈ Low v h a b c d, VNM.Dominates v x z → False := fun x m q => nd (done x m q)
  have es := W3.ex_sum v h a b c
  have x_ab : v {h, a, b} = v {h, a} + v {h, b} - lv v h + Ex v h {h, a, b} := by
    have := F.Eab; linarith
  have x_ac : v {h, a, c} = v {h, a} + v {h, c} - lv v h + Ex v h {h, a, c} := by
    have := F.Eac; linarith
  have x_bc : v {h, b, c} = v {h, b} + v {h, c} - lv v h + Ex v h {h, b, c} := by
    have := F.Ebc; linarith
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbc : [h, b, c].Nodup := by simp [hb, hc, bc]
  have pairD : ∀ (j : Fin 5) (x : Fin 5 → ℝ) (m : ℝ), h ≠ j → m < bb → x h = lv v h - m →
      ∀ y : ℝ, x j = v {h, j} - lv v h + y → y ≤ m → z j - v {h, j} + lv v h < y →
      VNM.Dominates v x z := by
    intro j x m hj mb f1 y fj ym yz
    exact dom_pair hj (by rw [f1, fj]; linarith) (by rw [f1]; linarith) (by rw [fj]; linarith)
  have Fr : Free c0 dq dr bb tp tq tr := by
    refine
      { pq := fun m sp sq sr I mb l1 l2 l3 => ?_, pr := fun m sp sq sr I mb l1 l2 l3 => ?_,
        qr := fun m sp sq sr I mb l1 l2 l3 => ?_, hp := fun m sp sq sr I mb l1 l2 => ?_,
        hq := fun m sp sq sr I mb l1 l2 => ?_, hr := fun m sp sq sr I mb l1 l2 => ?_ }
    all_goals
      obtain ⟨x, mx, f1, f5, f4, f3, f2⟩ := mk m sp sq sr (by linarith) I
      have tot := (I.sum c00 q0 qr).1
      refine no x mx ?_
    · -- through `hbc` (the triple without `r = a`)
      exact dom_triple nbc (by rw [f1, f3, f4]; linarith) (by rw [f1]; linarith)
        (by rw [f3]; linarith) (by rw [f4]; linarith)
    · exact dom_triple nac (by rw [f1, f2, f4]; linarith) (by rw [f1]; linarith)
        (by rw [f2]; linarith) (by rw [f4]; linarith)
    · exact dom_triple nab (by rw [f1, f2, f3]; linarith) (by rw [f1]; linarith)
        (by rw [f2]; linarith) (by rw [f3]; linarith)
    · exact pairD c x m hc mb f1 sp f4 l2 (by linarith)
    · exact pairD b x m hb mb f1 (sq + dq) f3 l2 (by linarith)
    · exact pairD a x m ha mb f1 (sr + dr) f2 l2 (by linarith)
  obtain ⟨I, tot⟩ := core_L c00 q0 qr b0 tle Fr
  have zd : z d = v {h, d} - lv v h := by linarith
  refine ⟨hz, bb, tp, tq, tr, bg, by rw [← hc0, ← hdq, ← hdr]; exact I, by linarith, zd,
    by linarith, by rw [← hdq]; linarith, by rw [← hdr]; linarith⟩

/-- (L), (B1), (B2), (B3) for a player of type D with `W` and the lower pieces. -/
theorem propsD (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : 0 ≤ W3.EE v h a b c) (h1 : Arm v h (lv v h)) :
    Props v h (W3.W v h a b c d ∪ Low v h a b c d) :=
  W3.props_W H T h1 _ fun z hz zK nl =>
    lower_D H T hE _ (fun x m => Or.inr m) z hz (fun m => zK (Or.inr m)) nl

end D3

/-! ## Witness -/

/-- The game `w3v`: player `0` has type D, players `1`, `2`, `3` are two-bad, player `4` has no bad
triple.  The core and the pieces satisfy external stability. -/
theorem witnessD : ∃ Kh : Fin 5 → Set (Fin 5 → ℝ),
    Kh 0 = W3.W w3v 0 1 2 3 4 ∪ D3.Low w3v 0 1 2 3 4 ∧
    ∀ z ∈ VNM.imputations w3v, z ∉ VNM.core w3v ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core w3v ∪ ⋃ h, Kh h, VNM.Dominates w3v x z := by
  obtain ⟨G, h5, T, hE, -⟩ := witnessW
  have two : ∀ p q : Fin 5, p ≠ q → w3v {p, q} = 30/100 := fun p q h =>
    w3_val _ 30 ((w3n_bounds _).2.1 (Finset.card_pair h))
  have XU : ∀ h : Fin 5, ∀ U ∈ tri h, Ex w3v h U = w3v U - 60/100 + lv w3v h := by
    intro h U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  have up : ∀ h : Fin 5, lv w3v h ≤ 3/40 := by
    intro h
    refine lv_le h _ ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le := (G.three _ c).2
      rw [two h x hx.symm, two h y hy.symm]; linarith
  have lo : ∀ h : Fin 5, 1/15 ≤ lv w3v h := fun h => by
    refine le_trans ?_ (le_max_left _ _)
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  have h1 : ∀ h : Fin 5, Arm w3v h (lv w3v h) := fun h u hu => by
    have four : w3v (Finset.univ.erase u) = 70/100 := by
      have : ∀ u : Fin 5, w3n (Finset.univ.erase u) = 70 := by decide
      exact w3_val _ 70 (this u)
    rw [two h u hu.symm, four]
    have := lo h
    norm_num
    linarith
  have sp : ∀ h j k x y : Fin 5, [h, j, k, x, y].Nodup → w3n {h, j, k} = 55 →
      lv w3v h = 3/40 := by
    intro h j k x y n s
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨-, -, hx, hy⟩, -⟩ := n0
    have a := arm_le_lv (v := w3v) n
    rw [two h x hx, two h y hy, w3_val _ 55 s] at a
    refine le_antisymm (up h) (le_trans (by norm_num) a)
  have badj : ∀ h : Fin 5, ∀ U ∈ tri h, 0 < Ex w3v h U →
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} := by
    intro h U hU b
    rw [XU h U hU] at b
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    have cases : ∀ U : Finset (Fin 5), U.card = 3 → w3n U = 45 ∨
        U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} := by decide
    rcases cases U hU.1.2 with q | q
    · rw [w3_val U 45 q] at b
      have := up h
      norm_num at b
      linarith
    · exact q
  have isbad : ∀ h : Fin 5, ∀ U ∈ tri h, w3n U = 55 → lv w3v h = 3/40 →
      Ex w3v h U = 1/40 := by
    intro h U hU s l
    rw [XU h U hU, w3_val U 55 s, l]; norm_num
  have l1 := sp 1 0 2 3 4 (by decide) (by decide)
  have l2 := sp 2 0 1 3 4 (by decide) (by decide)
  have l3 := sp 3 0 1 2 4 (by decide) (by decide)
  -- players `1`, `2`, `3`: two bad triples
  have two_bad : ∀ h b c : Fin 5, lv w3v h = 3/40 → [h, 0, b, c, 4].Nodup →
      ({h, 0, b} : Finset (Fin 5)) ∈ tri h → ({h, 0, c} : Finset (Fin 5)) ∈ tri h →
      w3n {h, 0, b} = 55 → w3n {h, 0, c} = 55 →
      (∀ U ∈ tri h, U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} →
        U = {h, 0, b} ∨ U = {h, 0, c}) → TwoBad w3v h 0 b c 4 := by
    intro h b c l n m1 m2 s1 s2 only
    have e1 := isbad h _ m1 s1 l
    have e2 := isbad h _ m2 s2 l
    exact ⟨n, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e1, e2],
      fun U hU q => only U hU (badj h U hU q)⟩
  have ex : ∀ h : Fin 5, h = 1 ∨ h = 2 ∨ h = 3 → ∀ U : Finset (Fin 5), U ∈ tri h →
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} → h ∈ U := by
    intro h _ U hU _
    simp only [tri, Finset.mem_filter] at hU
    exact hU.2
  have o1 : ∀ U : Finset (Fin 5), 1 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} →
      U = {1, 0, 2} ∨ U = {1, 0, 3} := by decide
  have o2 : ∀ U : Finset (Fin 5), 2 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} →
      U = {2, 0, 1} ∨ U = {2, 0, 3} := by decide
  have o3 : ∀ U : Finset (Fin 5), 3 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} →
      U = {3, 0, 1} ∨ U = {3, 0, 2} := by decide
  have mt : ∀ h x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
    fun h x y n => tri_mem h x y n
  have mem4 : ∀ h : Fin 5, ∀ U ∈ tri h, h ∈ U := fun h U hU => by
    simp only [tri, Finset.mem_filter] at hU
    exact hU.2
  have T1 := two_bad 1 2 3 l1 (by decide) (mt _ _ _ (by decide)) (mt _ _ _ (by decide))
    (by decide) (by decide) (fun U hU q => o1 U (mem4 1 U hU) q)
  have T2 := two_bad 2 1 3 l2 (by decide) (mt _ _ _ (by decide)) (mt _ _ _ (by decide))
    (by decide) (by decide) (fun U hU q => o2 U (mem4 2 U hU) q)
  have T3 := two_bad 3 1 2 l3 (by decide) (mt _ _ _ (by decide)) (mt _ _ _ (by decide))
    (by decide) (by decide) (fun U hU q => o3 U (mem4 3 U hU) q)
  have G4 : ∀ U ∈ tri 4, Ex w3v 4 U ≤ 0 := by
    intro U hU
    by_contra c
    have no : ∀ U : Finset (Fin 5), 4 ∈ U → ¬ (U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3}) := by
      decide
    exact no U (mem4 4 U hU) (badj 4 U hU (not_le.1 c))
  refine ⟨![W3.W w3v 0 1 2 3 4 ∪ D3.Low w3v 0 1 2 3 4, K2 w3v 1 0 2 3 4, K2 w3v 2 0 1 3 4,
    K2 w3v 3 0 1 2 4, Seg' w3v 4 0], rfl, external_of_props G h5 _ fun h => ?_⟩
  fin_cases h
  · exact D3.propsD G T hE (h1 0)
  · exact propsTwo G T1 (h1 1)
  · exact propsTwo G T2 (h1 2)
  · exact propsTwo G T3 (h1 3)
  · exact propsG G (by decide) G4 (h1 4)

#print axioms D3.core_L
#print axioms D3.propsD
#print axioms witnessD

end VNM.Tops
