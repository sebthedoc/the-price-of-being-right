import TypeD5

/-!
# Type N (`E < 0`): the lower pieces and (L) (THEOREM-H5 draft 6, [82.1], [82.2], [82.6])

`p, q, r` are the partners `c, b, a` of [21]; `dq = Delta - e2 <= dr = Delta - e3`.
A lower point of depth `m` (`x_h = l - m`) has `x_d = w_d - l` and the excesses `s_p, s_q, s_r` of
the three triples, with sum `E + m`.  `al = (E + dq) / 3`, `be = (E + dr) / 3`,
`H = (2 * (E + dq + dr) - be) / 3`.

* `InN`: the pieces `Zq, Zr, F, M, L` of [82.2].
* `core_L`: the case analysis of [82.6], as a statement about real numbers only.
* `propsN`: `W` and the lower pieces have (L), (B1), (B2), (B3).
* `witnessN`: external stability for a game in which the player `0` has type N.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace N3

/-- The pieces of type N: depth `m` and the excesses `(sp, sq, sr)`. -/
def InN (E dq dr al be H m sp sq sr : ℝ) : Prop :=
  0 ≤ m ∧
  -- Zq
  ((sq = E - 2 * sp ∧ sr = sp + m ∧ m ≤ al ∧ m ≤ sp ∧ sp ≤ (E + dq - m) / 2) ∨
  -- Zr
  (sq = sp + m ∧ sr = E - 2 * sp ∧ m ≤ be ∧ m ≤ sp ∧ sp ≤ (E + dr - m) / 2) ∨
  -- F
  (sp = m ∧ sr = E - sq ∧ m ≤ be ∧ E - 2 * m ≤ sq ∧ E - 2 * m ≤ sr ∧ m ≤ sq + dq ∧
    m ≤ sr + dr) ∨
  -- M
  (sp = (m + be) / 2 ∧ sp + sq + sr = E + m ∧ be ≤ m ∧ m ≤ H ∧ m ≤ sq + dq ∧ m ≤ sr + dr) ∨
  -- L
  (sp = (E + dq + dr) + m - 2 * H ∧ sq = H - dq ∧ sr = H - dr ∧ H ≤ m))

/-- The constants of type N. -/
structure Par (E dq dr al be H : ℝ) : Prop where
  neg : E < 0
  q0 : 0 ≤ dq
  qr : dq ≤ dr
  s0 : 0 ≤ E + dq
  al3 : 3 * al = E + dq
  be3 : 3 * be = E + dr
  H3 : 3 * H = 2 * (E + dq + dr) - be

theorem InN.sum {E dq dr al be H m sp sq sr : ℝ} (P : Par E dq dr al be H)
    (h : InN E dq dr al be H m sp sq sr) :
    sp + sq + sr = E + m ∧ 0 ≤ sp ∧ 0 ≤ sq + dq ∧ 0 ≤ sr + dr := by
  obtain ⟨E0, q0, qr, s0, a3, b3, h3⟩ := P
  obtain ⟨m0, h⟩ := h
  rcases h with ⟨a, b, d, e, f⟩ | ⟨a, b, d, e, f⟩ | ⟨a, b, d, e, f, g, i⟩ |
    ⟨a, b, d, e, f, g⟩ | ⟨a, b, d, e⟩
  all_goals
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- No point of the pieces of depth below `b` dominates the target `(tp, tq, tr)`. -/
structure Free (E dq dr al be H b tp tq tr : ℝ) : Prop where
  pq : ∀ m sp sq sr, InN E dq dr al be H m sp sq sr → m < b → tp < sp → tq < sq → 0 ≤ sr → False
  pr : ∀ m sp sq sr, InN E dq dr al be H m sp sq sr → m < b → tp < sp → tr < sr → 0 ≤ sq → False
  qr : ∀ m sp sq sr, InN E dq dr al be H m sp sq sr → m < b → tq < sq → tr < sr → 0 ≤ sp → False
  hp : ∀ m sp sq sr, InN E dq dr al be H m sp sq sr → m < b → tp < sp → sp ≤ m → False
  hq : ∀ m sp sq sr, InN E dq dr al be H m sp sq sr → m < b → tq < sq → sq + dq ≤ m → False
  hr : ∀ m sp sq sr, InN E dq dr al be H m sp sq sr → m < b → tr < sr → sr + dr ≤ m → False

/-- [82.6] for type N: a target with sum at most `E + b` that no piece of depth below `b` dominates
is itself a piece of depth `b`. -/
theorem core_L {E dq dr al be H b tp tq tr : ℝ} (P : Par E dq dr al be H) (b0 : 0 < b)
    (le : tp + tq + tr ≤ E + b) (F : Free E dq dr al be H b tp tq tr) :
    InN E dq dr al be H b tp tq tr ∧ tp + tq + tr = E + b := by
  have P' := P
  obtain ⟨E0, q0, qr, s0, a3, b3, h3⟩ := P'
  have done : ∀ sp sq sr, InN E dq dr al be H b sp sq sr → tp = sp → tq = sq → tr = sr →
      InN E dq dr al be H b tp tq tr ∧ tp + tq + tr = E + b := by
    intro sp sq sr h e1 e2 e3
    rw [e1, e2, e3]
    exact ⟨h, (h.sum P).1⟩
  have al0 : 0 ≤ al := by linarith
  have ab : al ≤ be := by linarith
  have be0 : 0 ≤ be := by linarith
  have D0 : 0 < E + dq + dr := by linarith
  have be3' : 3 * be ≤ E + dq + dr := by linarith
  have bH : be ≤ H := by linarith
  have H0 : 0 < H := by linarith
  have H2 : E + dq + dr ≤ 2 * H := by linarith
  -- the points `M` and `L`
  have mP : ∀ m sq sr : ℝ, be ≤ m → m ≤ H → (m + be) / 2 + sq + sr = E + m → m ≤ sq + dq →
      m ≤ sr + dr → InN E dq dr al be H m ((m + be) / 2) sq sr := fun m sq sr m1 m2 s q r =>
    ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, s, m1, m2, q, r⟩)))⟩
  have lP : ∀ m : ℝ, H ≤ m →
      InN E dq dr al be H m ((E + dq + dr) + m - 2 * H) (H - dq) (H - dr) := fun m m1 =>
    ⟨by linarith, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, m1⟩)))⟩
  -- `M_q` and `M_r`
  have kq : ∀ m, 0 < m → m < b → m ≤ H → m - dq ≤ tq := by
    intro m m0 mb mH
    by_contra n
    have n := not_le.1 n
    rcases le_or_gt m al with k | k
    · exact F.hq m ((E + dq - m) / 2) (m - dq) ((E + dq - m) / 2 + m)
        ⟨m0.le, Or.inl ⟨by ring, rfl, k, by linarith, le_rfl⟩⟩ mb n (by linarith)
    rcases le_or_gt m be with j | j
    · exact F.hq m m (m - dq) (E - (m - dq)) ⟨m0.le, Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, j, by linarith, by linarith, by linarith, by linarith⟩))⟩ mb n (by linarith)
    · exact F.hq m _ (m - dq) (E + m - (m + be) / 2 - (m - dq))
        (mP m _ _ j.le mH (by ring) (by linarith) (by linarith)) mb n (by linarith)
  have kr : ∀ m, 0 < m → m < b → m ≤ H → m - dr ≤ tr := by
    intro m m0 mb mH
    by_contra n
    have n := not_le.1 n
    rcases le_or_gt m be with j | j
    · exact F.hr m ((E + dr - m) / 2) ((E + dr - m) / 2 + m) (m - dr)
        ⟨m0.le, Or.inr (Or.inl ⟨rfl, by ring, j, by linarith, le_rfl⟩)⟩ mb n (by linarith)
    · exact F.hr m _ (E + m - (m + be) / 2 - (m - dr)) (m - dr)
        (mP m _ _ j.le mH (by ring) (by linarith) (by linarith)) mb n (by linarith)
  have lq : min b H - dq ≤ tq := D3.atLeast (fun m => m - dq) (lo := 0) (lt_min b0 H0)
    (fun m m1 m2 => kq m m1 (m2.trans_le (min_le_left _ _))
      (m2.le.trans (min_le_right _ _))) (-dq) 1 zero_le_one (fun m => by ring)
  have lr : min b H - dr ≤ tr := D3.atLeast (fun m => m - dr) (lo := 0) (lt_min b0 H0)
    (fun m m1 m2 => kr m m1 (m2.trans_le (min_le_left _ _))
      (m2.le.trans (min_le_right _ _))) (-dr) 1 zero_le_one (fun m => by ring)
  rcases le_or_gt b H with s1 | s1
  swap
  · -- `b > H`: the piece `L`
    rw [min_eq_right s1.le] at lq lr
    have lp : (E + dq + dr) + b - 2 * H ≤ tp := D3.atLeast
      (fun m => (E + dq + dr) + m - 2 * H) (lo := H) s1 (fun m m1 m2 => by
        by_contra n
        exact F.hp m _ _ _ (lP m m1.le) m2 (not_le.1 n) (by linarith))
      ((E + dq + dr) - 2 * H) 1 zero_le_one (fun m => by ring)
    exact done _ _ _ (lP b s1.le) (by linarith) (by linarith) (by linarith)
  rw [min_eq_left s1] at lq lr
  rcases le_or_gt b be with s2 | s2
  swap
  · -- `be < b <= H`: the piece `M`
    have lp : (b + be) / 2 ≤ tp := D3.atLeast (fun m => (m + be) / 2) (lo := be) s2 (fun m m1 m2 => by
      by_contra n
      exact F.hp m _ (m - dq) (E + m - (m + be) / 2 - (m - dq))
        (mP m _ _ m1.le (by linarith) (by ring) (by linarith) (by linarith)) m2 (not_le.1 n)
        (by linarith)) (be / 2) (1 / 2) (by norm_num) (fun m => by ring)
    by_cases g : tq + tr < E + (b - be) / 2
    · exfalso
      obtain ⟨m, m1, m2, -, m3⟩ := D3.near (b := b) (l1 := be + 2 * (tq + tr - E)) (l2 := be)
        (l3 := be) (by linarith) s2 s2
      obtain ⟨y, hy⟩ : ∃ w, w = (E + (m - be) / 2 - tq - tr) / 2 := ⟨_, rfl⟩
      have y0 : 0 < y := by linarith
      exact F.qr m _ (tq + y) (tr + y)
        (mP m _ _ m2.le (by linarith) (by linarith) (by linarith) (by linarith)) m3
        (by linarith) (by linarith) (by linarith)
    · have g := not_lt.1 g
      refine done ((b + be) / 2) tq tr (mP b _ _ s2.le s1 (by linarith) (by linarith)
        (by linarith)) (by linarith) rfl rfl
  -- `b <= be`
  have lp : b ≤ tp := D3.atLeast (fun m => m) (lo := 0) b0 (fun m m1 m2 => by
    by_contra n
    have n := not_le.1 n
    have u : max (E - 2 * m) (m - dq) ≤ 2 * m := max_le (by linarith) (by linarith)
    have w : max (E - 2 * m) (m - dq) ≤ E + dr - m := max_le (by linarith) (by linarith)
    have u1 := le_max_left (E - 2 * m) (m - dq)
    have u2 := le_max_right (E - 2 * m) (m - dq)
    exact F.hp m m (max (E - 2 * m) (m - dq)) (E - max (E - 2 * m) (m - dq))
      ⟨m1.le, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith, u1, by linarith, by linarith,
        by linarith⟩))⟩ m2 n le_rfl) 0 1 zero_le_one (fun m => by ring)
  have tqr : tq + tr ≤ E := by linarith
  by_cases Q : 2 * b ≤ tq
  · -- `Zr`
    have h1 : (E - tr) / 2 ≤ tp := by
      by_contra n
      obtain ⟨m, m1, m2⟩ := exists_between (not_le.1 n)
      exact F.pr 0 m (m + 0) (E - 2 * m) ⟨le_rfl, Or.inr (Or.inl
        ⟨rfl, rfl, be0, by linarith, by linarith⟩)⟩ b0 m1 (by linarith) (by linarith)
    have h2 : (E - tr) / 2 ≤ tq - b := by
      by_contra n
      have n := not_le.1 n
      obtain ⟨c, c1, c2, -, c3⟩ := D3.near (b := b) (l1 := tq - (E - tr) / 2) (l2 := 0) (l3 := 0)
        (by linarith) b0 b0
      obtain ⟨m, m1, m2⟩ := exists_between
        (max_lt (show tq - c < (E - tr) / 2 by linarith) (show c < (E - tr) / 2 by linarith))
      have u1 := (le_max_left _ _).trans_lt m1
      have u2 := (le_max_right _ _).trans_lt m1
      exact F.qr c m (m + c) (E - 2 * m) ⟨c2.le, Or.inr (Or.inl
        ⟨rfl, rfl, by linarith, u2.le, by linarith⟩)⟩ c3 (by linarith) (by linarith)
        (by linarith)
    refine done tp (tp + b) (E - 2 * tp) ⟨b0.le, Or.inr (Or.inl
      ⟨rfl, rfl, s2, lp, by linarith⟩)⟩ rfl (by linarith) (by linarith)
  by_cases R : 2 * b ≤ tr
  · -- `Zq`
    have ba : b ≤ al := by linarith
    have h1 : (E - tq) / 2 ≤ tp := by
      by_contra n
      obtain ⟨m, m1, m2⟩ := exists_between (not_le.1 n)
      exact F.pq 0 m (E - 2 * m) (m + 0) ⟨le_rfl, Or.inl
        ⟨rfl, rfl, al0, by linarith, by linarith⟩⟩ b0 m1 (by linarith) (by linarith)
    have h2 : (E - tq) / 2 ≤ tr - b := by
      by_contra n
      have n := not_le.1 n
      obtain ⟨c, c1, c2, -, c3⟩ := D3.near (b := b) (l1 := tr - (E - tq) / 2) (l2 := 0) (l3 := 0)
        (by linarith) b0 b0
      obtain ⟨m, m1, m2⟩ := exists_between
        (max_lt (show tr - c < (E - tq) / 2 by linarith) (show c < (E - tq) / 2 by linarith))
      have u1 := (le_max_left _ _).trans_lt m1
      have u2 := (le_max_right _ _).trans_lt m1
      exact F.qr c m (E - 2 * m) (m + c) ⟨c2.le, Or.inl
        ⟨rfl, rfl, by linarith, u2.le, by linarith⟩⟩ c3 (by linarith) (by linarith)
        (by linarith)
    refine done tp (E - 2 * tp) (tp + b) ⟨b0.le, Or.inl
      ⟨rfl, rfl, ba, lp, by linarith⟩⟩ rfl (by linarith) (by linarith)
  -- `F`
  have Q := not_le.1 Q
  have R := not_le.1 R
  by_cases g : tq + tr < E
  · exfalso
    obtain ⟨m, m1, m2, m4, m3⟩ := D3.near (b := b) (l1 := tq / 2) (l2 := tr / 2) (l3 := 0)
      (by linarith) (by linarith) b0
    obtain ⟨y, y1, y2⟩ := exists_between (show max tq (E - 2 * m) < min (E - tr) (2 * m) from
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
    have u1 := (le_max_left _ _).trans_lt y1
    have u2 := (le_max_right _ _).trans_lt y1
    have u3 := y2.trans_le (min_le_left _ _)
    have u4 := y2.trans_le (min_le_right _ _)
    exact F.qr m m y (E - y) ⟨m4.le, Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, by linarith, u2.le, by linarith, by linarith, by linarith⟩))⟩ m3 u1
      (by linarith) m4.le
  · have g := not_lt.1 g
    refine done b tq (E - tq) ⟨b0.le, Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, s2, by linarith, by linarith, by linarith, by linarith⟩))⟩ (by linarith) rfl
      (by linarith)

/-! ## The pieces in the game -/

/-- The lower pieces of type N. -/
def Low (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ ∃ m sp sq sr : ℝ, m ≤ lv v h ∧
    InN (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
      (Ex v h {h, a, b} - Ex v h {h, b, c}) (Ex v h {h, b, c} / 3) (Ex v h {h, a, c} / 3)
      ((2 * Ex v h {h, a, b} - Ex v h {h, a, c} / 3) / 3) m sp sq sr ∧
    x h = lv v h - m ∧ x d = v {h, d} - lv v h ∧
    x c = v {h, c} - lv v h + sp ∧
    x b = v {h, b} - lv v h + (sq + (Ex v h {h, a, b} - Ex v h {h, a, c})) ∧
    x a = v {h, a} - lv v h + (sr + (Ex v h {h, a, b} - Ex v h {h, b, c}))}

theorem lower_N (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : W3.EE v h a b c < 0) (K : Set (Fin 5 → ℝ)) (sub : Low v h a b c d ⊆ K) :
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
  obtain ⟨c0, hc0⟩ : ∃ w, w = W3.EE v h a b c := ⟨_, rfl⟩
  obtain ⟨dq, hdq⟩ : ∃ w, w = Ex v h {h, a, b} - Ex v h {h, a, c} := ⟨_, rfl⟩
  obtain ⟨dr, hdr⟩ : ∃ w, w = Ex v h {h, a, b} - Ex v h {h, b, c} := ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ w, w = Ex v h {h, b, c} / 3 := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ w, w = Ex v h {h, a, c} / 3 := ⟨_, rfl⟩
  obtain ⟨HH, hHH⟩ : ∃ w, w = (2 * Ex v h {h, a, b} - Ex v h {h, a, c} / 3) / 3 := ⟨_, rfl⟩
  have P : N3.Par c0 dq dr al be HH := by
    have := T.bbc
    constructor <;> linarith
  -- a point of the pieces
  have mk : ∀ m sp sq sr : ℝ, m ≤ lv v h → InN c0 dq dr al be HH m sp sq sr →
      ∃ x ∈ Low v h a b c d, x h = lv v h - m ∧ x d = v {h, d} - lv v h ∧
        x c = v {h, c} - lv v h + sp ∧ x b = v {h, b} - lv v h + (sq + dq) ∧
        x a = v {h, a} - lv v h + (sr + dr) := by
    intro m sp sq sr mg I
    obtain ⟨tot, p0, q1, r1⟩ := I.sum P
    obtain ⟨f1, f2, f3, f4, f5⟩ := pt_vals n (lv v h - m) (v {h, a} - lv v h + (sr + dr))
      (v {h, b} - lv v h + (sq + dq)) (v {h, c} - lv v h + sp) (v {h, d} - lv v h)
    refine ⟨_, ⟨imp_of H n _ ?_ ?_ ?_ ?_ ?_ ?_, m, sp, sq, sr, mg, by rw [← hc0, ← hdq, ← hdr, ← hHH, ← hal, ← hbe]; exact I,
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
  · have I : InN c0 dq dr al be HH 0 0 0 c0 := by
      obtain ⟨E0, q0, qr, s0, a3, b3, h3⟩ := P
      exact ⟨le_rfl, Or.inr (Or.inr (Or.inl ⟨rfl, by ring, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩))⟩
    obtain ⟨x, mx, f1, f5, -⟩ := mk 0 0 0 c0 F.g0 I
    exact done x mx (dom_pair hd (by rw [f1, f5]; linarith) (by rw [f1]; linarith)
      (by rw [f5]; exact u))
  have u := not_lt.1 u
  obtain ⟨tp, htp⟩ : ∃ w, w = z c - v {h, c} + lv v h := ⟨_, rfl⟩
  obtain ⟨tq, htq⟩ : ∃ w, w = z b - v {h, b} + lv v h - dq := ⟨_, rfl⟩
  obtain ⟨tr, htr⟩ : ∃ w, w = z a - v {h, a} + lv v h - dr := ⟨_, rfl⟩
  have total : tp + tq + tr = c0 + bb - (z d - v {h, d} + lv v h) := by
    have f3' := F.f3
    have dD := F.dD
    linarith
  have tle : tp + tq + tr ≤ c0 + bb := by linarith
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
  have Fr : Free c0 dq dr al be HH bb tp tq tr := by
    refine
      { pq := fun m sp sq sr I mb l1 l2 l3 => ?_, pr := fun m sp sq sr I mb l1 l2 l3 => ?_,
        qr := fun m sp sq sr I mb l1 l2 l3 => ?_, hp := fun m sp sq sr I mb l1 l2 => ?_,
        hq := fun m sp sq sr I mb l1 l2 => ?_, hr := fun m sp sq sr I mb l1 l2 => ?_ }
    all_goals
      obtain ⟨x, mx, f1, f5, f4, f3, f2⟩ := mk m sp sq sr (by linarith) I
      have tot := (I.sum P).1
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
  obtain ⟨I, tot⟩ := core_L P b0 tle Fr
  have zd : z d = v {h, d} - lv v h := by linarith
  refine ⟨hz, bb, tp, tq, tr, bg, by rw [← hc0, ← hdq, ← hdr, ← hHH, ← hal, ← hbe]; exact I, by linarith, zd,
    by linarith, by rw [← hdq]; linarith, by rw [← hdr]; linarith⟩

/-- (L), (B1), (B2), (B3) for a player of type N with `W` and the lower pieces. -/
theorem propsN (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : W3.EE v h a b c < 0) (h1 : Arm v h (lv v h)) :
    Props v h (W3.W v h a b c d ∪ Low v h a b c d) :=
  W3.props_W H T h1 _ fun z hz zK nl =>
    lower_N H T hE _ (fun x m => Or.inr m) z hz (fun m => zK (Or.inr m)) nl

end N3

/-! ## Witness -/

/-- In hundredths: pairs 30, triple `012` 55, `013` and `023` 53, the others 45, four-sets 70. -/
def w4n (S : Finset (Fin 5)) : ℕ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 30
  else if S.card = 3 then
    (if S = {0, 1, 2} then 55 else if S = {0, 1, 3} ∨ S = {0, 2, 3} then 53 else 45)
  else if S.card = 4 then 70 else 100

noncomputable def w4v (S : Finset (Fin 5)) : ℝ := (w4n S : ℝ) / 100

theorem w4n_bounds : ∀ S : Finset (Fin 5),
    (S.card = 1 → w4n S = 0) ∧ (S.card = 2 → w4n S = 30) ∧
    (S.card = 3 → 45 ≤ w4n S ∧ w4n S ≤ 55) ∧ (S.card = 4 → w4n S = 70) := by decide

theorem w4n_sa : ∀ S T : Finset (Fin 5), Disjoint S T → w4n S + w4n T ≤ w4n (S ∪ T) := by decide

theorem w4n_h5 : ∀ p q : Fin 5, p ≠ q →
    ∑ j ∈ Finset.univ \ {p, q}, w4n {p, q, j} ≤ 100 + 2 * w4n {p, q} := by decide

theorem w4_val (S : Finset (Fin 5)) (k : ℕ) (h : w4n S = k) : w4v S = k / 100 := by
  unfold w4v; rw [h]

theorem w4_game : Game w4v where
  univ := by rw [w4_val _ 100 (by decide)]; norm_num
  single i := by rw [w4_val _ 0 ((w4n_bounds _).1 rfl)]; norm_num
  two S h := by rw [w4_val _ 30 ((w4n_bounds S).2.1 h)]; norm_num
  three S h := by
    have q := (w4n_bounds S).2.2.1 h
    unfold w4v
    have a : (45:ℝ) ≤ w4n S := by exact_mod_cast q.1
    have b : (w4n S : ℝ) ≤ 55 := by exact_mod_cast q.2
    constructor <;> linarith
  four S h := by rw [w4_val _ 70 ((w4n_bounds S).2.2.2 h)]; norm_num
  empty := by rw [w4_val _ 0 (by decide)]; norm_num

/-- The hypotheses can hold: player `0` is of type N (excesses `.025, .005, .005`, `E = -.015`). -/
theorem witnessW4 : Game w4v ∧ H5 w4v ∧ ThreeBad w4v 0 1 2 3 4 ∧ W3.EE w4v 0 1 2 3 < 0 ∧
    Arm w4v 0 (lv w4v 0) := by
  have h5 : H5 w4v := by
    intro p q h
    have : ((∑ j ∈ Finset.univ \ {p, q}, w4n {p, q, j} : ℕ) : ℝ) ≤ 100 + 2 * w4n {p, q} := by
      exact_mod_cast w4n_h5 p q h
    rw [Nat.cast_sum] at this
    unfold Pn w4v
    rw [← Finset.sum_div]
    linarith
  have two : ∀ p q : Fin 5, p ≠ q → w4v {p, q} = 30/100 := fun p q h =>
    w4_val _ 30 ((w4n_bounds _).2.1 (Finset.card_pair h))
  have rows : Lev w4v 0 (3/40) := by
    refine ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two 0 j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le := (w4_game.three _ c).2
      rw [two 0 x hx.symm, two 0 y hy.symm]; linarith
  have l : lv w4v 0 = 3/40 := by
    refine le_antisymm (lv_le 0 _ rows) ?_
    have := arm_le_lv (v := w4v) (h := 0) (j := 1) (k := 2) (x := 3) (y := 4) (by decide)
    rw [two 0 3 (by decide), two 0 4 (by decide), w4_val {0, 1, 2} 55 (by decide)] at this
    exact le_trans (by norm_num) this
  have exv : ∀ x y : Fin 5, ∀ k : ℕ, [(0:Fin 5), x, y].Nodup → w4n {0, x, y} = k →
      Ex w4v 0 {0, x, y} = k / 100 - 21/40 := by
    intro x y k nd e
    have nd0 := nd
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at nd0
    unfold Ex
    rw [X_triple _ _ _ nd, w4_val _ k e, two 0 x nd0.1.1, two 0 y nd0.1.2, l]
    ring
  have e1 := exv 1 2 55 (by decide) (by decide)
  have e2 := exv 1 3 53 (by decide) (by decide)
  have e3 := exv 2 3 53 (by decide) (by decide)
  have bad : ∀ U : Finset (Fin 5), U.card = 3 → 0 ∈ U → w4n U = 45 ∨
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} := by decide
  have XU : ∀ U ∈ tri 0, Ex w4v 0 U = w4v U - 60/100 + lv w4v 0 := by
    intro U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two 0 j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  refine ⟨w4_game, h5, ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num,
    by rw [e3]; norm_num, by rw [e1, e2]; norm_num, by rw [e2, e3], fun U hU q => ?_⟩, ?_, ?_⟩
  · have hU' := hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU'
    rcases bad U hU'.1.2 hU'.2 with b | b
    · rw [XU U hU, w4_val U 45 b, l] at q
      norm_num at q
    · exact b
  · unfold W3.EE; rw [e1, e2, e3]; norm_num
  · intro u hu
    have four : w4v (Finset.univ.erase u) = 70/100 := by
      have : ∀ u : Fin 5, w4n (Finset.univ.erase u) = 70 := by decide
      exact w4_val _ 70 (this u)
    rw [four, two 0 u hu.symm, l]
    norm_num

/-- The game `w4v`: player `0` has type N, players `1`, `2` are two-bad, players `3`, `4` have no bad
triple.  The core and the pieces satisfy external stability. -/
theorem witnessN : ∃ Kh : Fin 5 → Set (Fin 5 → ℝ),
    Kh 0 = W3.W w4v 0 1 2 3 4 ∪ N3.Low w4v 0 1 2 3 4 ∧
    ∀ z ∈ VNM.imputations w4v, z ∉ VNM.core w4v ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core w4v ∪ ⋃ h, Kh h, VNM.Dominates w4v x z := by
  obtain ⟨G, h5, T, hE, -⟩ := witnessW4
  have two : ∀ p q : Fin 5, p ≠ q → w4v {p, q} = 30/100 := fun p q h =>
    w4_val _ 30 ((w4n_bounds _).2.1 (Finset.card_pair h))
  have XU : ∀ h : Fin 5, ∀ U ∈ tri h, Ex w4v h U = w4v U - 60/100 + lv w4v h := by
    intro h U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  have up : ∀ h : Fin 5, lv w4v h ≤ 3/40 := by
    intro h
    refine lv_le h _ ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le := (G.three _ c).2
      rw [two h x hx.symm, two h y hy.symm]; linarith
  have lo : ∀ h : Fin 5, 1/15 ≤ lv w4v h := fun h => by
    refine le_trans ?_ (le_max_left _ _)
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  have h1 : ∀ h : Fin 5, Arm w4v h (lv w4v h) := fun h u hu => by
    have four : w4v (Finset.univ.erase u) = 70/100 := by
      have : ∀ u : Fin 5, w4n (Finset.univ.erase u) = 70 := by decide
      exact w4_val _ 70 (this u)
    rw [two h u hu.symm, four]
    have := lo h
    norm_num
    linarith
  have sp : ∀ h j k x y : Fin 5, [h, j, k, x, y].Nodup → w4n {h, j, k} = 55 →
      lv w4v h = 3/40 := by
    intro h j k x y n s
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨-, -, hx, hy⟩, -⟩ := n0
    have a := arm_le_lv (v := w4v) n
    rw [two h x hx, two h y hy, w4_val _ 55 s] at a
    refine le_antisymm (up h) (le_trans (by norm_num) a)
  have badj : ∀ h : Fin 5, ∀ U ∈ tri h, 0 < Ex w4v h U →
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} := by
    intro h U hU b
    rw [XU h U hU] at b
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    have cases : ∀ U : Finset (Fin 5), U.card = 3 → w4n U = 45 ∨
        U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} := by decide
    rcases cases U hU.1.2 with q | q
    · rw [w4_val U 45 q] at b
      have := up h
      norm_num at b
      linarith
    · exact q
  have isbad : ∀ h : Fin 5, ∀ U ∈ tri h, ∀ k : ℕ, w4n U = k → lv w4v h = 3/40 →
      Ex w4v h U = k / 100 - 21/40 := by
    intro h U hU k s l
    rw [XU h U hU, w4_val U k s, l]; ring
  have l1 := sp 1 0 2 3 4 (by decide) (by decide)
  have l2 := sp 2 0 1 3 4 (by decide) (by decide)
  -- players `1`, `2`: two bad triples
  have two_bad : ∀ h b c : Fin 5, lv w4v h = 3/40 → [h, 0, b, c, 4].Nodup →
      ({h, 0, b} : Finset (Fin 5)) ∈ tri h → ({h, 0, c} : Finset (Fin 5)) ∈ tri h →
      w4n {h, 0, b} = 55 → w4n {h, 0, c} = 53 →
      (∀ U ∈ tri h, U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} →
        U = {h, 0, b} ∨ U = {h, 0, c}) → TwoBad w4v h 0 b c 4 := by
    intro h b c l n m1 m2 s1 s2 only
    have e1 := isbad h _ m1 55 s1 l
    have e2 := isbad h _ m2 53 s2 l
    exact ⟨n, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e1, e2]; norm_num,
      fun U hU q => only U hU (badj h U hU q)⟩
  have ex : ∀ h : Fin 5, h = 1 ∨ h = 2 → ∀ U : Finset (Fin 5), U ∈ tri h → h ∈ U := by
    intro h _ U hU
    simp only [tri, Finset.mem_filter] at hU
    exact hU.2
  have o1 : ∀ U : Finset (Fin 5), 1 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} →
      U = {1, 0, 2} ∨ U = {1, 0, 3} := by decide
  have o2 : ∀ U : Finset (Fin 5), 2 ∈ U → U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} →
      U = {2, 0, 1} ∨ U = {2, 0, 3} := by decide
  have mt : ∀ h x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
    fun h x y n => tri_mem h x y n
  have mem4 : ∀ h : Fin 5, ∀ U ∈ tri h, h ∈ U := fun h U hU => by
    simp only [tri, Finset.mem_filter] at hU
    exact hU.2
  have T1 := two_bad 1 2 3 l1 (by decide) (mt _ _ _ (by decide)) (mt _ _ _ (by decide))
    (by decide) (by decide) (fun U hU q => o1 U (mem4 1 U hU) q)
  have T2 := two_bad 2 1 3 l2 (by decide) (mt _ _ _ (by decide)) (mt _ _ _ (by decide))
    (by decide) (by decide) (fun U hU q => o2 U (mem4 2 U hU) q)
  -- player `3`: its level is at most `1 / 15` and it has no bad triple
  have u3 : lv w4v 3 ≤ 1/15 := by
    refine lv_le 3 _ ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two 3 j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le : ∀ x y : Fin 5, 3 ≠ x → 3 ≠ y → x ≠ y → w4n (Finset.univ \ {x, y}) ≤ 53 := by
        decide
      have le : (w4n (Finset.univ \ {x, y}) : ℝ) ≤ 53 := by exact_mod_cast le x y hx.symm hy.symm xy
      have le : w4v (Finset.univ \ {x, y}) ≤ 53/100 := by unfold w4v; linarith
      rw [two 3 x hx.symm, two 3 y hy.symm]; linarith
  have G3 : ∀ U ∈ tri 3, Ex w4v 3 U ≤ 0 := by
    intro U hU
    have hU' := hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU'
    have le : ∀ U : Finset (Fin 5), U.card = 3 → 3 ∈ U → w4n U ≤ 53 := by decide
    have le : (w4n U : ℝ) ≤ 53 := by exact_mod_cast le U hU'.1.2 hU'.2
    have le : w4v U ≤ 53/100 := by unfold w4v; linarith
    rw [XU 3 U hU]; linarith
  have G4 : ∀ U ∈ tri 4, Ex w4v 4 U ≤ 0 := by
    intro U hU
    by_contra c
    have no : ∀ U : Finset (Fin 5), 4 ∈ U → ¬ (U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3}) := by
      decide
    exact no U (mem4 4 U hU) (badj 4 U hU (not_le.1 c))
  refine ⟨![W3.W w4v 0 1 2 3 4 ∪ N3.Low w4v 0 1 2 3 4, K2 w4v 1 0 2 3 4, K2 w4v 2 0 1 3 4,
    Seg' w4v 3 0, Seg' w4v 4 0], rfl, external_of_props G h5 _ fun h => ?_⟩
  fin_cases h
  · exact N3.propsN G T hE (h1 0)
  · exact propsTwo G T1 (h1 1)
  · exact propsTwo G T2 (h1 2)
  · exact propsG G (by decide) G3 (h1 3)
  · exact propsG G (by decide) G4 (h1 4)

#print axioms N3.core_L
#print axioms N3.propsN
#print axioms witnessN

end VNM.Tops
