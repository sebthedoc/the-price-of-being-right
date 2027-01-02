import CutP0

/-!
[J.4]-[J.6] for a four-cycle player with `sigma <= 0` under the cuts.
-/

set_option maxHeartbeats 8000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace P3

theorem lowerH (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ (U v h a b c d ∩ {x | x h ≤ lv v h}) ∪ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ (U v h a b c d ∩ {x | x h ≤ lv v h}) ∪ Low v h a b c d, VNM.Dominates v x z := by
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
  have no : ∀ x, x ∈ (U v h a b c d ∩ {x | x h ≤ lv v h}) ∪ Low v h a b c d → VNM.Dominates v x z → False :=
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
      ∃ x ∈ (U v h a b c d ∩ {x | x h ≤ lv v h}) ∪ Low v h a b c d, x h = lv v h - k ∧
        x a = v {h, a} - lv v h + ja ∧ x b = v {h, b} - lv v h + jb ∧
        x c = v {h, c} - lv v h + jc ∧ x d = v {h, d} - lv v h + jd := by
    intro k ja jb jc jd km I
    obtain ⟨x, mx, r⟩ := mkL H T k ja jb jc jd (by linarith) I
    exact ⟨x, Or.inr mx, r⟩
  have pairD : ∀ (j : Fin 5) (x : Fin 5 → ℝ) (k y : ℝ), h ≠ j →
      x ∈ (U v h a b c d ∩ {x | x h ≤ lv v h}) ∪ Low v h a b c d → k < m → x h = lv v h - k →
      x j = v {h, j} - lv v h + y → y ≤ k → z j - v {h, j} + lv v h < y → False := by
    intro j x k y hj mx km f1 fj yk yz
    exact no x mx (dom_pair hj (by rw [f1, fj]; linarith) (by rw [f1]; linarith)
      (by rw [fj]; linarith))
  refine core_L P m0 total
    { T := fun k ja jb jc jd I km l1 l2 l3 => ?_, S := fun k ja jb jc jd I km l1 l2 l3 => ?_,
      R := fun k ja jb jc jd I km l1 l2 l3 => ?_, pa := fun k ja jb jc jd I km l1 l2 => ?_,
      pb := fun k ja jb jc jd I km l1 l2 => ?_, pc := fun k ja jb jc jd I km l1 l2 => ?_,
      pd := fun k ja jb jc jd I km l1 l2 => ?_ }
  · have pt' : ∃ x ∈ (U v h a b c d ∩ {x | x h ≤ lv v h}) ∪ Low v h a b c d, x h = lv v h - k ∧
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
        exact ⟨x, Or.inl ⟨mx, show x h ≤ lv v h from by rw [f1]; linarith⟩, by rw [f1, k0]; ring,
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

theorem unsafe_a4 (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (K : Set (Fin 5 → ℝ)) (sK : ∀ x, x ∈ U v h a b c d → v {b, c} ≤ x b + x c → x ∈ K) (zK : z ∉ K)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (lz : Lev v h (z h))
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
      (2 * (lv v h + (k0 + eta)) - v {h, b} - v {h, c} + v {b, c} ≤ be + ga) →
      ∃ x ∈ K, VNM.Dominates v x z := by
    intro eta al be ga de eta0 ke al0 be0 top eg ed tot way cb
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
    have xm : x ∈ K := sK x mx (by rw [xb, xc]; linarith)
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
      obtain ⟨s0, s1⟩ := on
      have g1 : max 0 (be0 - (D - e)) = sc := by rw [max_eq_right b0]; linarith
      have g2 : max 0 (sa - (D - e')) = 0 := max_eq_left (by linarith)
      refine sK z ⟨hz, k0, sa, sb, k00, by linarith, sa0, sb0, by linarith, ?_, by linarith,
        by linarith, by linarith, ?_, ?_⟩ (P2 b c bc)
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
        (by linarith) g1.symm g2.symm (by linarith) ?_ (by linarith [jb])
      rcases way with w | w
      · exact Or.inl ⟨by linarith, w⟩
      · exact Or.inr (Or.inl ⟨by linarith, w, by linarith⟩)
    rcases pos with p | p
    · obtain ⟨eta, x1, x2, x3⟩ := room (be0 - sb) (by linarith)
      exact point eta x1 x2 (Or.inl (by linarith))
    · obtain ⟨eta, x1, x2, x3⟩ := room (be0 - (D - e) - sc) (by linarith)
      exact point eta x1 x2 (Or.inr (by linarith))

theorem unsafe_b4 (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (K : Set (Fin 5 → ℝ)) (sK : ∀ x, x ∈ U v h a b c d → v {a, d} ≤ x a + x d → v {b, c} ≤ x b + x c → x ∈ K) (zK : z ∉ K)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (lz : Lev v h (z h))
    (kap : 2 * lv v h + 2 * Ex v h {h, b, d} + v {b, c} ≤ v {h, b} + v {h, c})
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
      (2 * (lv v h + (k0 + eta)) - v {h, a} - v {h, d} + v {a, d} ≤ al + de) →
      (2 * (lv v h + (k0 + eta)) - v {h, b} - v {h, c} + v {b, c} ≤ be + ga) →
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
    have xm : x ∈ K := sK x mx (by rw [xa, xd]; linarith) (by rw [xb, xc]; linarith)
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
      obtain ⟨s0, s1⟩ := on
      have g1 : max 0 (sb - (D - e)) = 0 := max_eq_left (by linarith)
      have g2 : max 0 (al0 - (D - e')) = sd := by rw [max_eq_right a0]; linarith
      refine sK z ⟨hz, k0, sa, sb, k00, by linarith, sa0, sb0, by linarith, ?_, by linarith,
        by linarith, by linarith, ?_, ?_⟩ (P2 a d ad) (P2 b c bc)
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
        (by linarith) g1.symm g2.symm (by linarith) ?_ (by linarith [ja]) (by rw [← he'] at kap; linarith)
      rcases way with w | w
      · exact Or.inl ⟨w, by linarith⟩
      · exact Or.inr (Or.inr ⟨by linarith, w, by linarith⟩)
    rcases pos with p | p
    · obtain ⟨eta, x1, x2, x3⟩ := room (al0 - sa) (by linarith)
      exact point eta x1 x2 (Or.inl (by linarith))
    · obtain ⟨eta, x1, x2, x3⟩ := room (al0 - (D - e') - sd) (by linarith)
      exact point eta x1 x2 (Or.inr (by linarith))
end P3

namespace FL

/-- The cut of the couple at `d` implies that of the couple at `a`, so only the pairs `ad` and
`bc` are cut, and `ad` only when the couple at `a` is joint. -/
theorem cutF (H : Game v) {h a b c d : Fin 5} (T : FourT v h a b c d) {x : Fin 5 → ℝ}
    (ca : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 →
      v {a, d} ≤ x a + x d)
    (cb : v {b, c} ≤ x b + x c) : x ∈ Cut v h := by
  intro i j C
  obtain ⟨u, w, n, bu, bw, J⟩ := C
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
      (x = a ∧ (y = b ∨ y = c)) ∨ (x = b ∧ (y = a ∨ y = d)) ∨ (x = c ∧ (y = a ∨ y = d)) ∨
        (x = d ∧ (y = b ∨ y = c)) := by
    intro x y m q
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨hx, hy⟩, xy⟩ := m0
    have xm : x ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    have ym : y ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    rcases T.only _ (tri_mem h x y m) q with o | o | o | o <;> rw [o] at xm ym <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hx, Ne.symm hy, false_or]
        at xm ym <;>
      rcases xm with r | r <;> rcases ym with s | s
    all_goals first
      | exact absurd (r.trans s.symm) xy
      | exact Or.inl ⟨r, Or.inl s⟩
      | exact Or.inl ⟨r, Or.inr s⟩
      | exact Or.inr (Or.inl ⟨r, Or.inl s⟩)
      | exact Or.inr (Or.inl ⟨r, Or.inr s⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨r, Or.inl s⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨r, Or.inr s⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, Or.inl s⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, Or.inr s⟩))
  have p1 := bad i u (by simp [hi, hu, iu]) bu
  have p2 := bad i w (by simp [hi, hw, iw]) bw
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 nt ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hj, false_or] at m
  have pick : ∀ p q : Fin 5, (u = p ∨ u = q) → (w = p ∨ w = q) → (u = p ∧ w = q) ∨
      (u = q ∧ w = p) := by
    rintro p q (r | r) (s | s)
    · exact absurd (r.trans s.symm) uw
    · exact Or.inl ⟨r, s⟩
    · exact Or.inr ⟨r, s⟩
    · exact absurd (r.trans s.symm) uw
  have other : ∀ o p q : Fin 5, i = o → (j = a ∨ j = b ∨ j = c ∨ j = d) →
      (u = p ∨ u = q) → (w = p ∨ w = q) → j ≠ o ∧ j ≠ p ∧ j ≠ q := by
    intro o p q io _ pu pw
    refine ⟨fun e => ij (io.trans e.symm), fun e => ?_, fun e => ?_⟩
    · rcases pick p q pu pw with ⟨r, -⟩ | ⟨-, s⟩
      exacts [uj (r.trans e.symm), wj (s.trans e.symm)]
    · rcases pick p q pu pw with ⟨-, s⟩ | ⟨r, -⟩
      exacts [wj (s.trans e.symm), uj (r.trans e.symm)]
  have cases4 : (i = a ∧ (u = b ∨ u = c) ∧ (w = b ∨ w = c)) ∨
      (i = b ∧ (u = a ∨ u = d) ∧ (w = a ∨ w = d)) ∨
      (i = c ∧ (u = a ∨ u = d) ∧ (w = a ∨ w = d)) ∨
      (i = d ∧ (u = b ∨ u = c) ∧ (w = b ∨ w = c)) := by
    rcases p1 with ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ <;>
      rcases p2 with ⟨r', s'⟩ | ⟨r', s'⟩ | ⟨r', s'⟩ | ⟨r', s'⟩
    all_goals first
      | exact Or.inl ⟨r, s, s'⟩
      | exact Or.inr (Or.inl ⟨r, s, s'⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨r, s, s'⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, s, s'⟩))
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
  rcases cases4 with ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩
  · obtain ⟨n1, n2, n3⟩ := other a b c r m pu pw
    have jd : j = d := by
      rcases m with q | q | q | q
      exacts [absurd q n1, absurd q n2, absurd q n3, q]
    rw [r, jd]
    rw [r, jd] at J
    refine ca ?_
    rcases pick b c pu pw with ⟨s, t⟩ | ⟨s, t⟩ <;> rw [s, t] at J <;> linarith
  · obtain ⟨n1, n2, n3⟩ := other b a d r m pu pw
    have jc : j = c := by
      rcases m with q | q | q | q
      exacts [absurd q n2, absurd q n1, q, absurd q n3]
    rw [r, jc]
    exact cb
  · obtain ⟨n1, n2, n3⟩ := other c a d r m pu pw
    have jb : j = b := by
      rcases m with q | q | q | q
      exacts [absurd q n2, q, absurd q n1, absurd q n3]
    rw [r, jb, Finset.pair_comm, add_comm]
    exact cb
  · obtain ⟨n1, n2, n3⟩ := other d b c r m pu pw
    have ja : j = a := by
      rcases m with q | q | q | q
      exacts [q, absurd q n2, absurd q n3, absurd q n1]
    rw [r, ja, Finset.pair_comm, add_comm]
    rw [r, ja] at J
    refine ca ?_
    -- `J_d > 0` implies `J_a > 0`
    have hdb : v {h, d, b} = v {h, b, d} := by
      rw [Finset.pair_comm]
    have hdc : v {h, d, c} = v {h, c, d} := by rw [Finset.pair_comm]
    have J' : 0 < 2 * v {h, b, d} + 2 * v {h, c, d} + v {h, a} + v {a, d} - 3 * v {h, d} - 2 := by
      rcases pick b c pu pw with ⟨s, t⟩ | ⟨s, t⟩ <;> rw [s, t, hdb, hdc, Finset.pair_comm d a] at J
        <;> linarith
    have N := zn H T.nodup
    have Eab := N.Eab
    have Eac := N.Eac
    have Ebd := N.Ebd
    have Ecd := N.Ecd
    have f := N.f
    have le2 := T.le2
    have lecd := T.lecd
    linarith

/-- **A cut four-cycle player with `sigma <= 0`.**  The only lowered threshold is at the fifth
players `c`, `d`, from `l_h + E_hcd` on.  Demands on the partners `a`, `b`. -/
theorem four_cut (H : Game v) {h a b c d : Fin 5} (T : FourT v h a b c d)
    (h1 : Arm v h (lv v h))
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c})
    (K : Set (Fin 5 → ℝ)) (s1 : P3.U v h a b c d ∩ Cut v h ⊆ K)
    (s2 : P3.Low v h a b c d ⊆ K) (s3 : ZK v h a b c d ⊆ K)
    (paa : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 →
      PaP v h a b c d K)
    (pab : 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2 →
      PaP v h b a d c K)
    (sra : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 →
      SrvP v h a b c d K)
    (srb : 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2 →
      SrvP v h b a d c K) :
    PropsT v h K (fun j t => Thr v h j t ∨ ((j = c ∨ j = d) ∧ lv v h + Ex v h {h, c, d} ≤ t)) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := zdata H T h5a h5b h5c
  have D := Z.D
  have H' := cut_game H T
  have T' := cut_bad H T
  have lv' := cut_lv H T
  have imp' := cut_imp (v := v) T
  have lev' : ∀ t, Lev v h t → Lev (cut v h c d) h t := fun t l =>
    (lev_lv (v := cut v h c d) h).mono (lv'.symm ▸ lv_le h _ l)
  have N := zn H n
  have Eab := N.Eab
  have Eac := N.Eac
  have Ebd := N.Ebd
  have Ecd := N.Ecd
  have Ead := N.Ead
  have Ebc := N.Ebc
  have f := N.f
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have bac := T.bac
  have bbd := T.bbd
  have bcd := T.bcd
  have sg := T.sig
  have hba : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  have kap : 2 * lv v h + v {a, d} ≤ v {h, a} + v {h, d} ∧
      2 * lv v h + v {b, c} ≤ v {h, b} + v {h, c} := by
    obtain ⟨x, y⟩ := P3.ljP H' T'
    rw [lv', cut_pair n ad, cut_pair n ha, cut_pair n hd] at x
    rw [lv', cut_pair n bc, cut_pair n hb, cut_pair n hc] at y
    exact ⟨x, y⟩
  obtain ⟨ka, kb⟩ := kap
  have La : Lc v h a b c d = lv v h + Ex v h {h, a, c} := by unfold Lc; linarith
  have Lb : Lc v h b a d c = lv v h + Ex v h {h, b, d} := by unfold Lc; rw [hba]; linarith
  have na : [h, a, b, c, d].Nodup := n
  have nb : [h, b, a, d, c].Nodup := by
    simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
  have mkF : ∀ k al be : ℝ, 0 ≤ k → k ≤ Ex v h {h, a, c} → 0 ≤ al → 0 ≤ be →
      al + be ≤ Ex v h {h, a, b} + k →
      al + be + max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) +
        max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) = Ex v h {h, a, b} + 3 * k →
      ∃ x ∈ P3.U v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
        x b = v {h, b} - (lv v h + k) + be ∧
        x c = v {h, c} - (lv v h + k) + max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) ∧
        x d = v {h, d} - (lv v h + k) + max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) := by
    intro k al be k0 ke al0 be0 top tot
    obtain ⟨e1, e2, e3⟩ := cut_exs H T
    have R := P3.mkU H' T' k al be _ _ k0 (e2.symm ▸ ke) al0 be0 (e1.symm ▸ top) rfl rfl
      (by rw [e1, e2, e3]; exact tot)
    rw [cut_U H T, e1, e2, e3, lv', cut_pair n ha, cut_pair n hb, cut_pair n hc,
      cut_pair n hd] at R
    exact R
  -- [J.3]: the two-bad points of both couples satisfy all cuts
  have tbA : ∀ x, TB v h a b c d x → x ∈ P3.U v h a b c d ∩ Cut v h := by
    intro x t
    have tot : x h + x a + x b + x c + x d = 1 := (sum5 x n).symm.trans (t.imp.1.trans H.univ)
    have k0 := t.k0
    have al0 := t.al0
    have mu0 := t.mu0
    have pw := t.pw
    have qw := t.qw
    have bce := t.bc
    rw [La] at mu0
    have t' : TB (cut v h c d) h a b c d x := by
      have m1 : a ∈ ({h, a, b} : Finset (Fin 5)) := by simp
      have m2 : a ∈ ({h, a, c} : Finset (Fin 5)) := by simp
      have c1 : cut v h c d {h, a, b} = v {h, a, b} := cut_tri n (Ne.symm ha) ac ad m1
      have c2 : cut v h c d {h, a, c} = v {h, a, c} := cut_tri n (Ne.symm ha) ac ad m2
      have cu : cut v h c d Finset.univ = v Finset.univ := cut_card n (by simp)
      have L' : Lc (cut v h c d) h a b c d = Lc v h a b c d := by
        unfold Lc; rw [c1, c2, cut_pair n hd, cut_pair n ha]
      refine ⟨imp'.symm ▸ t.imp, by rw [lv']; exact t.k0, by rw [cut_pair n ha]; exact t.al0,
        by rw [L', cut_pair n ha]; exact t.mu0, by rw [cut_pair n hd]; exact t.pw,
        by rw [cut_pair n ad]; exact t.qw, by rw [c1, c2]; exact t.bc⟩
    have m := (P3.tbPa H' T' t').1
    rw [cut_U H T] at m
    refine ⟨m, cutF H T (fun _ => qw) ?_⟩
    linarith
  have tbB : ∀ x, TB v h b a d c x → x ∈ P3.U v h a b c d ∩ Cut v h := by
    intro x t
    have tot : x h + x a + x b + x c + x d = 1 := (sum5 x n).symm.trans (t.imp.1.trans H.univ)
    have k0 := t.k0
    have al0 := t.al0
    have mu0 := t.mu0
    have pw := t.pw
    have qw := t.qw
    have bce := t.bc
    rw [Lb] at mu0
    have t' : TB (cut v h c d) h b a d c x := by
      have m1 : b ∈ ({h, b, a} : Finset (Fin 5)) := by simp
      have m2 : b ∈ ({h, b, d} : Finset (Fin 5)) := by simp
      have c1 : cut v h c d {h, b, a} = v {h, b, a} := cut_tri n (Ne.symm hb) bc bd m1
      have c2 : cut v h c d {h, b, d} = v {h, b, d} := cut_tri n (Ne.symm hb) bc bd m2
      have L' : Lc (cut v h c d) h b a d c = Lc v h b a d c := by
        unfold Lc; rw [c1, c2, cut_pair n hc, cut_pair n hb]
      refine ⟨imp'.symm ▸ t.imp, by rw [lv']; exact t.k0, by rw [cut_pair n hb]; exact t.al0,
        by rw [L', cut_pair n hb]; exact t.mu0, by rw [cut_pair n hc]; exact t.pw,
        by rw [cut_pair n bc]; exact t.qw, by rw [c1, c2]; exact t.bc⟩
    have m := (P3.tbPb H' T' t').1
    rw [cut_U H T] at m
    refine ⟨m, cutF H T (fun _ => ?_) qw⟩
    linarith
  have P2' : ∀ z : Fin 5 → ℝ, (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) →
      ∀ p q : Fin 5, p ≠ q → cut v h c d {p, q} ≤ z p + z q := fun z P2 p q pq => by
    rw [cut_pair n pq]; exact P2 p q pq
  have sub : ∀ z : Fin 5 → ℝ, (∃ x ∈ K, VNM.Dominates v x z) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
  have zfin : ∀ (z x : Fin 5 → ℝ), x ∈ ZK v h a b c d → VNM.Dominates v x z →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z x xm q => ⟨x, Or.inl (s3 xm), q⟩
  refine ⟨fun z hz zK _ nl => ?_, fun j jh z hz zK _ zj lz lj nt => ?_,
    fun S Sc hS z hz zK _ P2 lz _ ns => ?_, ?_⟩
  · -- (L)
    have up : ∀ x, x ∈ P3.U v h a b c d → x h ≤ lv v h → x ∈ Cut v h := by
      intro x m low
      obtain ⟨-, k, al, be, k0, -, al0, be0, -, -, xh, xa, xb, xc, xd⟩ := m
      have z1 := le_max_left (0:ℝ) (be - (Ex v h {h, a, b} - Ex v h {h, a, c}))
      have z2 := le_max_left (0:ℝ) (al - (Ex v h {h, a, b} - Ex v h {h, b, d}))
      exact cutF H T (fun _ => by rw [xa, xd]; linarith) (by rw [xb, xc]; linarith)
    have zn' : z ∉ (P3.U (cut v h c d) h a b c d ∩ {x | x h ≤ lv (cut v h c d) h}) ∪
        P3.Low (cut v h c d) h a b c d := by
      rw [cut_U H T, cut_Low H T, lv']
      rintro (⟨m, low⟩ | m)
      exacts [zK (s1 ⟨m, up z m low⟩), zK (s2 m)]
    obtain ⟨x, m, dm⟩ := P3.lowerH H' T' z (imp'.symm ▸ hz) zn'
      (fun l => nl ((lev_lv h).mono (lv' ▸ lv_le h _ l)))
    rw [cut_U H T, cut_Low H T, lv'] at m
    refine ⟨x, Or.inl ?_, cut_dom T dm⟩
    rcases m with ⟨m, low⟩ | m
    exacts [s1 ⟨m, up x m low⟩, s2 m]
  · -- (B1)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have m' : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    have nt1 : ¬ Thr v h j (z h) := fun a' => nt (Or.inl a')
    have thr : (j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) →
        (j = b ∨ j = c → lv v h + Ex v h {h, b, d} ≤ z h) →
        lv v h + Ex v h {h, c, d} ≤ z h → Thr v h j (z h) := by
      intro ca cb big
      refine ⟨lz, h1.mono L, fun U U' cU mU cU' mU' cp => ?_⟩
      have mem : ∀ V : Finset (Fin 5), V.card = 3 → h ∈ V → V ∈ tri h := fun V x y => by
        simp only [_root_.VNM.Tops.tri, Finset.mem_filter, Finset.mem_powersetCard]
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
      have fin : Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) →
          X v h U + X v h U' + 3 * fv v h ≤ z h := fun q => by
        unfold Ex at q D
        linarith
      apply fin
      have le1 := T.le1
      have le2 := T.le2
      have lecd := T.lecd
      have bcd := T.bcd
      have sg := T.sig
      have k0 : 0 ≤ z h - lv v h := by linarith
      have symm : ∀ x y : Finset (Fin 5), Couple h j x y → Couple h j y x := by
        rintro x y ⟨ne, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · exact ⟨ne.symm, Or.inl c'.symm⟩
        · exact ⟨ne.symm, Or.inr (Or.inl ⟨m2, m1⟩)⟩
        · exact ⟨ne.symm, Or.inr (Or.inr ⟨m2, m1⟩)⟩
      have C1 : Couple h j {h, a, b} {h, a, c} →
          Ex v h {h, a, b} + Ex v h {h, a, c} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
        rintro ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · have x1 : a ∈ ({h, a, b} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
          have x2 : a ∈ ({h, a, c} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
          exact absurd x2 (Finset.disjoint_left.1 c' x1)
        · have : j = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or] at m1 m2
            rcases m1 with r | r
            · exact r
            rcases m2 with r' | r'
            · exact r'
            exact absurd (r.symm.trans r') bc
          linarith [ca (Or.inl this)]
        · have : j = d := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or, not_or] at m1 m2
            rcases m' with r | r | r | r
            · exact absurd r m1.1
            · exact absurd r m1.2
            · exact absurd r m2.2
            · exact r
          linarith [ca (Or.inr this)]
      have C2 : Couple h j {h, a, b} {h, b, d} →
          Ex v h {h, a, b} + Ex v h {h, b, d} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
        rintro ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · have x1 : b ∈ ({h, a, b} : Finset (Fin 5)).erase h := by simp [Ne.symm hb]
          have x2 : b ∈ ({h, b, d} : Finset (Fin 5)).erase h := by simp [Ne.symm hb]
          exact absurd x2 (Finset.disjoint_left.1 c' x1)
        · have : j = b := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or] at m1 m2
            rcases m1 with r | r
            · rcases m2 with r' | r'
              · exact r'
              exact absurd (r.symm.trans r') ad
            · exact r
          linarith [cb (Or.inl this)]
        · have : j = c := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or, not_or] at m1 m2
            rcases m' with r | r | r | r
            · exact absurd r m1.1
            · exact absurd r m1.2
            · exact r
            · exact absurd r m2.2
          linarith [cb (Or.inr this)]
      have C3 : Ex v h {h, a, c} + Ex v h {h, b, d} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
        linarith
      rcases T.only U (mem U cU mU) bU with r | r | r | r <;>
        rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r' | r' <;>
        rw [r, r'] at cp ⊢
      all_goals first
        | exact absurd rfl cp.1
        | exact C1 cp
        | exact C2 cp
        | exact C3
        | (rw [add_comm]; exact C1 (symm _ _ cp))
        | (rw [add_comm]; exact C2 (symm _ _ cp))
        | (rw [add_comm]; exact C3)
        | linarith
    have zj0 := z0 j
    have fin : ∀ (y : ℝ) (x : Fin 5 → ℝ), x ∈ ZK v h a b c d → x h = y → x j = v {h, j} - y →
        z h < y → y < v {h, j} - z j → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro y x xm xh xj y1 y4
      refine zfin z x xm (dom_pair (p := h) (q := j) (Ne.symm jh) ?_ ?_ ?_)
      all_goals linarith
    have pick : z h < lv v h + Ex v h {h, c, d} → ∃ y, z h < y ∧
        y < lv v h + Ex v h {h, c, d} ∧ y < v {h, j} - z j := by
      intro zr
      obtain ⟨y, y1, y2⟩ := exists_between (lt_min zr (show z h < v {h, j} - z j by linarith))
      exact ⟨y, y1, y2.trans_le (min_le_left _ _), y2.trans_le (min_le_right _ _)⟩
    have sa := Z.sa
    have sb := Z.sb
    have sc := Z.sc
    have sd := Z.sd
    have X1 := Z.X1
    have Had : Ex v h {h, a, d} ≤ 0 := by linarith
    have Hbc : Ex v h {h, b, c} ≤ 0 := by linarith
    have up : ∀ cap : ℝ, z h - lv v h < cap → ∃ k, 0 ≤ k ∧ k < cap ∧ z h - lv v h < k ∧
        k < v {h, j} - z j - lv v h := by
      intro cap cl
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min cl (show z h - lv v h < v {h, j} - z j - lv v h by linarith))
      exact ⟨k, by linarith, k2.trans_le (min_le_left _ _), k1, k2.trans_le (min_le_right _ _)⟩
    rcases m' with r | r | r | r
    · by_cases low : z h < lv v h + Ex v h {h, a, c}
      · by_cases J : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2
        · rw [r] at zj lj
          refine sub z (pair_pts H na J z L (lv_le _ _ lj) (by rw [La]; exact low) zj K
            (fun y ly yL yw _ => ?_) (paa J))
          obtain ⟨x, t, e1, e2⟩ := tb_pt H na y ly yL yw
          exact ⟨x, s1 (tbA x t), e1, e2⟩
        obtain ⟨k, k0, kc, k1, k2⟩ := up (Ex v h {h, a, c}) (by linarith)
        obtain ⟨be, hbe⟩ : ∃ w, w = (Ex v h {h, a, b} + 3 * k +
            (Ex v h {h, a, b} - Ex v h {h, a, c})) / 2 := ⟨_, rfl⟩
        have g1 : max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) =
            be - (Ex v h {h, a, b} - Ex v h {h, a, c}) := max_eq_right (by linarith)
        have g2 : max 0 ((0:ℝ) - (Ex v h {h, a, b} - Ex v h {h, b, d})) = 0 :=
          max_eq_left (by linarith)
        obtain ⟨x, mx, xh, xa, xb, xc, -⟩ := mkF k 0 be k0 kc.le le_rfl (by linarith)
          (by linarith) (by rw [g1, g2]; linarith)
        rw [g1] at xc
        have cx : x ∈ Cut v h := cutF H T (fun c' => (J c').elim) (by rw [xb, xc]; linarith)
        refine sub z ⟨x, s1 ⟨mx, cx⟩, ?_⟩
        rw [r] at k2
        exact dom_pair ha (by rw [xh, xa]; linarith) (by rw [xh]; linarith)
          (by rw [xa, r] at *; linarith)
      have ca := not_lt.1 low
      by_cases zr : z h < lv v h + Ex v h {h, c, d}
      · obtain ⟨y, y1, y3, y4⟩ := pick zr
        obtain ⟨x, xm, e1, e2, -⟩ := mem_Z H Z (y - lv v h) 0 (y - lv v h + Ex v h {h, a, c})
          (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith)
        exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
      refine (nt1 (thr (fun _ => ca) (fun q => ?_) (not_lt.1 zr))).elim
      rcases q with q | q
      · exact absurd (r.symm.trans q) ab
      · exact absurd (r.symm.trans q) ac
    · by_cases low : z h < lv v h + Ex v h {h, b, d}
      · by_cases J : 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2
        · rw [r] at zj lj
          refine sub z (pair_pts H nb J z L (lv_le _ _ lj) (by rw [Lb]; exact low) zj K
            (fun y ly yL yw _ => ?_) (pab J))
          obtain ⟨x, t, e1, e2⟩ := tb_pt H nb y ly yL yw
          exact ⟨x, s1 (tbB x t), e1, e2⟩
        have kap : 2 * lv v h + 2 * Ex v h {h, b, d} + v {b, c} ≤ v {h, b} + v {h, c} := by
          rw [hba] at J
          linarith [not_lt.1 J]
        obtain ⟨k, k0, kc, k1, k2⟩ := up (Ex v h {h, b, d}) (by linarith)
        obtain ⟨al, hal⟩ : ∃ w, w = (Ex v h {h, a, b} + 3 * k +
            (Ex v h {h, a, b} - Ex v h {h, b, d})) / 2 := ⟨_, rfl⟩
        have g1 : max 0 ((0:ℝ) - (Ex v h {h, a, b} - Ex v h {h, a, c})) = 0 :=
          max_eq_left (by linarith)
        have g2 : max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) =
            al - (Ex v h {h, a, b} - Ex v h {h, b, d}) := max_eq_right (by linarith)
        obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mkF k al 0 k0 (by linarith) (by linarith) le_rfl
          (by linarith) (by rw [g1, g2]; linarith)
        rw [g1] at xc
        rw [g2] at xd
        have cx : x ∈ Cut v h := cutF H T (fun _ => by rw [xa, xd]; linarith)
          (by rw [xb, xc]; linarith)
        refine sub z ⟨x, s1 ⟨mx, cx⟩, ?_⟩
        exact dom_pair hb (by rw [xh, xb]; linarith) (by rw [xh]; linarith)
          (by rw [xb, r] at *; linarith)
      have cb := not_lt.1 low
      by_cases zr : z h < lv v h + Ex v h {h, c, d}
      · obtain ⟨y, y1, y3, y4⟩ := pick zr
        obtain ⟨x, xm, e1, -, e3, -⟩ := mem_Z H Z (y - lv v h) (Ex v h {h, a, b} + (y - lv v h))
          (y - lv v h - Ex v h {h, b, d}) (by linarith) (by linarith) (by linarith) le_rfl
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
      refine (nt1 (thr (fun q => ?_) (fun _ => cb) (not_lt.1 zr))).elim
      rcases q with q | q
      · exact absurd (q.symm.trans r) ab
      · exact absurd (r.symm.trans q) bd
    · have zr : z h < lv v h + Ex v h {h, c, d} := not_le.1 fun q => nt (Or.inr ⟨Or.inl r, q⟩)
      obtain ⟨y, y1, y3, y4⟩ := pick zr
      obtain ⟨x, xm, e1, -, -, e4, -⟩ := mem_Z H Z (y - lv v h)
        (Ex v h {h, a, c} + (y - lv v h)) 0
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
    · have zr : z h < lv v h + Ex v h {h, c, d} := not_le.1 fun q => nt (Or.inr ⟨Or.inr r, q⟩)
      obtain ⟨y, y1, y3, y4⟩ := pick zr
      obtain ⟨mx, hmx⟩ : ∃ w, w = max (max 0 (y - lv v h + Ex v h {h, a, d}))
          (Ex v h {h, a, c} - (y - lv v h)) := ⟨_, rfl⟩
      have mx0 : 0 ≤ mx := hmx ▸ (le_max_left _ _).trans (le_max_left _ _)
      have mx1 : y - lv v h + Ex v h {h, a, d} ≤ mx :=
        hmx ▸ (le_max_right _ _).trans (le_max_left _ _)
      have mx4 : Ex v h {h, a, c} - (y - lv v h) ≤ mx := hmx ▸ le_max_right _ _
      have mx2 : mx ≤ Ex v h {h, a, b} - Ex v h {h, b, d} := by
        rw [hmx]; exact max_le (max_le (by linarith) (by linarith)) (by linarith)
      obtain ⟨x, xm, e1, -, -, -, e5⟩ := mem_Z H Z (y - lv v h) mx (2 * (y - lv v h))
        (by linarith) (by linarith) mx0 (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
  · -- (B2)
    have L := lv_le h _ (lz h)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    by_cases uns : z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c} ∨
        z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d}
    · refine sub z ?_
      have down : (∃ x ∈ K, VNM.Dominates (cut v h c d) x z) → ∃ x ∈ K, VNM.Dominates v x z :=
        fun ⟨x, m, dm⟩ => ⟨x, m, cut_dom T dm⟩
      obtain ⟨e1, e2, e3⟩ := cut_exs H T
      rcases uns with u | u
      · by_cases J : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2
        · have U0 : 0 < Lc v h a b c d - z h - (z h + z a - v {h, a}) := by rw [La]; linarith
          by_cases side : v {a, d} - z a ≤ v {h, d} - z h
          · exact joint_case_ge H na z hz P2 L U0 side K (fun x t _ => s1 (tbA x t)) zK
          refine sra J z hz P2 (lv_le _ _ (lz a)) ?_ (not_le.1 side) zK
          have La' : Lc v a h b c d = Lc v h a b c d - v {h, d} + v {a, d} := by
            have c1 : ∀ x : Fin 5, ({a, h, x} : Finset (Fin 5)) = {h, a, x} := fun x =>
              Finset.insert_comm a h {x}
            unfold Lc; rw [c1, c1, Finset.pair_comm a h]; ring
          rw [La', Finset.pair_comm a h]; linarith [not_le.1 side]
        refine down (P3.unsafe_a4 H' T' z (imp'.symm ▸ hz) K (fun x m q => ?_) zK (P2' z P2)
          (lev' _ (lz h)) ?_)
        · rw [cut_U H T] at m
          rw [cut_pair n bc] at q
          exact s1 ⟨m, cutF H T (fun c' => (J c').elim) q⟩
        · rw [lv', e2, cut_pair n ha]; exact u
      · by_cases J : 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2
        · have U0 : 0 < Lc v h b a d c - z h - (z h + z b - v {h, b}) := by rw [Lb]; linarith
          by_cases side : v {b, c} - z b ≤ v {h, c} - z h
          · exact joint_case_ge H nb z hz P2 L U0 side K (fun x t _ => s1 (tbB x t)) zK
          refine srb J z hz P2 (lv_le _ _ (lz b)) ?_ (not_le.1 side) zK
          have Lb' : Lc v b h a d c = Lc v h b a d c - v {h, c} + v {b, c} := by
            have c1 : ∀ x : Fin 5, ({b, h, x} : Finset (Fin 5)) = {h, b, x} := fun x =>
              Finset.insert_comm b h {x}
            unfold Lc; rw [c1, c1, Finset.pair_comm b h]; ring
          rw [Lb', Finset.pair_comm b h]; linarith [not_le.1 side]
        have kap : 2 * lv v h + 2 * Ex v h {h, b, d} + v {b, c} ≤ v {h, b} + v {h, c} := by
          rw [hba] at J
          linarith [not_lt.1 J]
        refine down (P3.unsafe_b4 H' T' z (imp'.symm ▸ hz) K (fun x m q q' => ?_) zK (P2' z P2)
          (lev' _ (lz h)) ?_ ?_)
        · rw [cut_U H T] at m
          rw [cut_pair n ad] at q
          rw [cut_pair n bc] at q'
          exact s1 ⟨m, cutF H T (fun _ => q) q'⟩
        · rw [lv', e3, cut_pair n bc, cut_pair n hb, cut_pair n hc]; exact kap
        · rw [lv', e3, cut_pair n hb]; exact u
    rw [not_or, not_lt, not_lt] at uns
    obtain ⟨Ua, Ub⟩ := uns
    have s0 : ∀ j, h ≠ j → 0 ≤ z h + z j - v {h, j} := fun j hj => by
      have := P2 h j hj; linarith
    have sa0 := s0 a ha
    have sb0 := s0 b hb
    have Ead : Ex v h {h, a, d} ≤ 0 := by
      have := Z.sa; have := T.bac; linarith
    have Ebc : Ex v h {h, b, c} ≤ 0 := by
      have := Z.sb; have := T.bbd; linarith
    by_cases zr : z h < lv v h + Ex v h {h, c, d}
    · obtain ⟨x, xm, xd⟩ := Z_upper H Z z hz (fun q => zK (s3 q)) L zr (P2 h a ha)
        (P2 h b hb) (P2 h c hc) (P2 h d hd) (by linarith) (by linarith) (by linarith)
        (by linarith)
      exact zfin z x xm xd
    exfalso
    apply ns
    have big := not_lt.1 zr
    have D3 : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := D
    -- the couples of bad triples
    have two : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' →
        Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) ∨
        ∃ p, p ≠ h ∧ p ∈ U ∧ p ∈ U' ∧
          Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) + (z h + z p - v {h, p}) := by
      intro U m U' m' ne
      have le1 := T.le1
      have le2 := T.le2
      have lecd := T.lecd
      have bab := T.bab
      have sg := T.sig
      have max : ∀ V ∈ tri h, Ex v h V ≤ Ex v h {h, a, b} := fun V mV => by
        by_cases q : 0 < Ex v h V
        · rcases T.only V mV q with r | r | r | r <;> rw [r]
          · exact le1
          · exact le2.trans le1
          · exact lecd
        · linarith [not_lt.1 q]
      have a1 := max U m
      have a2 := max U' m'
      by_cases bU : 0 < Ex v h U
      swap
      · exact Or.inl (by linarith [not_lt.1 bU])
      by_cases bU' : 0 < Ex v h U'
      swap
      · exact Or.inl (by linarith [not_lt.1 bU'])
      have c1 : Ex v h {h, a, b} + Ex v h {h, a, c} ≤ Ex v h {h, a, b} + (z h - lv v h)
          + (z h + z a - v {h, a}) := by linarith
      have c2 : Ex v h {h, a, b} + Ex v h {h, b, d} ≤ Ex v h {h, a, b} + (z h - lv v h)
          + (z h + z b - v {h, b}) := by linarith
      rcases T.only U m bU with r | r | r | r <;> rcases T.only U' m' bU' with r' | r' | r' | r'
      all_goals first
        | exact absurd (r.trans r'.symm) ne
        | exact Or.inl (by rw [r, r']; linarith)
        | (refine Or.inr ⟨a, Ne.symm ha, ?_, ?_, ?_⟩
           · rw [r]; simp
           · rw [r']; simp
           · rw [r, r']; linarith)
        | (refine Or.inr ⟨b, Ne.symm hb, ?_, ?_, ?_⟩
           · rw [r]; simp
           · rw [r']; simp
           · rw [r, r']; linarith)
    have disj : ∀ j k x o : Fin 5, [h, j, k].Nodup → [h, x, o].Nodup → j ≠ x → j ≠ o →
        k ≠ x → k ≠ o → Ex v h {h, j, k} + Ex v h {h, x, o}
          ≤ 3 * (lv v h - fv v h) + (z h - lv v h) := by
      intro j k x o m1 m2 jx jo kx ko
      have m10 := m1
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at m10
      obtain ⟨⟨hj, hk⟩, jk⟩ := m10
      have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, x, o} :=
        tri_ne_of_mem (x := j) (by simp) (by simp [Ne.symm hj, jx, jo])
      rcases two _ (tri_mem h j k m1) _ (tri_mem h x o m2) ne with r | ⟨p, ph, p1, p2, -⟩
      · linarith
      simp only [Finset.mem_insert, Finset.mem_singleton, ph, false_or] at p1 p2
      rcases p1 with r1 | r1 <;> rcases p2 with r2 | r2
      · exact absurd (r1.symm.trans r2) jx
      · exact absurd (r1.symm.trans r2) jo
      · exact absurd (r1.symm.trans r2) kx
      · exact absurd (r1.symm.trans r2) ko
    refine safe_of_excess h1 z (lz h) S Sc hS (fun j k x o nn _ => ?_)
      (fun j k x o nn _ => ?_) (fun j k x o nn _ => ?_)
    all_goals
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at nn
      obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn
    · exact disj j k x o (by simp [hj, hk, jk]) (by simp [hx, ho, xo]) jx jo kx ko
    · have P := P2 h j hj
      have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, j, o} :=
        tri_ne_of_mem (x := k) (by simp) (by simp [Ne.symm hk, Ne.symm jk, ko])
      rcases two _ (tri_mem h j k (by simp [hj, hk, jk])) _ (tri_mem h j o (by simp [hj, ho, jo]))
        ne with r | ⟨p, ph, p1, p2, r⟩
      · linarith
      have pj : p = j := by
        simp only [Finset.mem_insert, Finset.mem_singleton, ph, false_or] at p1 p2
        rcases p1 with r1 | r1
        · exact r1
        rcases p2 with r2 | r2
        · exact r2
        exact absurd (r1.symm.trans r2) ko
      rw [pj] at r
      linarith
    · exact disj j x k o (by simp [hj, hx, jx]) (by simp [hk, ho, ko]) jk jo (Ne.symm kx) xo
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ q
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

/-- The core serves the pairs with `c` and `d` from `l_h + E_hcd` on. -/
theorem four_pd (H : Game v) {h a b c d : Fin 5} (T : FourT v h a b c d)
    (h1 : Arm v h (lv v h))
    (z : Fin 5 → ℝ) (lz : Lev v h (z h)) (big : lv v h + Ex v h {h, c, d} ≤ z h)
    (w : Fin 5) (hw : w = c ∨ w = d) (hd : Thr v w h (z w))
    (hlt : z h + z w < v {h, w}) (hP : Pn v h w ≤ v {h, w}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd'⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have bcd := T.bcd
  have sg := T.sig
  have bbd := T.bbd
  have L := lv_le h _ lz
  have N := zn H n
  have f := three_f (v := v) n
  have D := (tnums H T).D
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [_root_.VNM.Tops.tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  have x1 := X_triple (v := v) h a b (show [h, a, b].Nodup by simp [ha, hb, ab])
  have x2 := X_triple (v := v) h a c (show [h, a, c].Nodup by simp [ha, hc, ac])
  have x3 := X_triple (v := v) h b d (show [h, b, d].Nodup by simp [hb, hd', bd])
  have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
  have good : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ≠ {h, a, b} →
      ({h, x, y} : Finset (Fin 5)) ≠ {h, a, c} → ({h, x, y} : Finset (Fin 5)) ≠ {h, b, d} →
      ({h, x, y} : Finset (Fin 5)) ≠ {h, c, d} → Ex v h {h, x, y} ≤ 0 := by
    intro x y m n1 n2 n3 n4
    refine not_lt.1 fun q => ?_
    rcases T.only _ (tri_mem h x y m) q with r | r | r | r
    exacts [n1 r, n2 r, n3 r, n4 r]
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
    have fin : Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) →
        X v h U + X v h U' + 3 * fv v h ≤ z h := fun q => by
      unfold Ex at q D
      linarith
    apply fin
    have k0 : 0 ≤ z h - lv v h := by linarith
    -- a couple of the two shared-partner kinds does not meet `w`
    have no : ∀ p x y : Fin 5, p ≠ h → w ≠ h → w ≠ p → (w = x ∨ w = y) → x ≠ y →
        x ≠ h → y ≠ h → x ≠ p → y ≠ p → U = {h, p, x} → U' = {h, p, y} → False := by
      intro p x y ph wh wp wxy xy xh yh xp yp eU eU'
      obtain ⟨-, cc⟩ := cp
      have pU : p ∈ U := by rw [eU]; simp
      have pU' : p ∈ U' := by rw [eU']; simp
      have both : w ∈ U → w ∈ U' → False := by
        intro q q'
        rw [eU] at q
        rw [eU'] at q'
        simp only [Finset.mem_insert, Finset.mem_singleton, wh, wp, false_or] at q q'
        exact xy (q.symm.trans q')
      rcases cc with c' | ⟨m1, m2⟩ | ⟨m1, m2⟩
      · exact Finset.disjoint_left.1 c' (Finset.mem_erase.2 ⟨ph, pU⟩)
          (Finset.mem_erase.2 ⟨ph, pU'⟩)
      · exact both m1 m2
      · rcases side with q | q
        exacts [m1 q, m2 q]
    have wh : w ≠ h := by rcases hw with r | r <;> rw [r] <;> exact Ne.symm (by assumption)
    have wa : w ≠ a := by
      rcases hw with r | r <;> rw [r]
      exacts [Ne.symm ac, Ne.symm ad]
    have wb : w ≠ b := by
      rcases hw with r | r <;> rw [r]
      exacts [Ne.symm bc, Ne.symm bd]
    have n1 : U = {h, a, b} → U' = {h, a, c} → w = c → False := fun e e' r =>
      no a b c (Ne.symm ha) wh wa (Or.inr r) bc (Ne.symm hb) (Ne.symm hc) (Ne.symm ab)
        (Ne.symm ac) e e'
    have n2 : U = {h, a, b} → U' = {h, b, d} → w = d → False := fun e e' r => by
      refine no b a d (Ne.symm hb) wh wb (Or.inr r) ad (Ne.symm ha) (Ne.symm hd') ab
        (Ne.symm bd) (by rw [e, Finset.pair_comm]) e'
    have n1' : U = {h, a, c} → U' = {h, a, b} → w = c → False := fun e e' r =>
      no a c b (Ne.symm ha) wh wa (Or.inl r) (Ne.symm bc) (Ne.symm hc) (Ne.symm hb) (Ne.symm ac)
        (Ne.symm ab) e e'
    have n2' : U = {h, b, d} → U' = {h, a, b} → w = d → False := fun e e' r => by
      refine no b d a (Ne.symm hb) wh wb (Or.inl r) (Ne.symm ad) (Ne.symm hd') (Ne.symm ha)
        (Ne.symm bd) ab e (by rw [e', Finset.pair_comm])
    -- and in those couples `w` is in neither triple
    have out : ∀ p q : Fin 5, w ≠ p → w ≠ q → w ∉ ({h, p, q} : Finset (Fin 5)) := by
      intro p q x y m
      simp only [Finset.mem_insert, Finset.mem_singleton, wh, x, y, or_self] at m
    have m1 : U = {h, a, b} → U' = {h, a, c} → False := fun e e' => by
      rcases hw with r | r
      · exact n1 e e' r
      · rw [e, e'] at side
        have wc : w ≠ c := by rw [r]; exact Ne.symm cd
        rcases side with q | q
        exacts [out a b wa wb q, out a c wa wc q]
    have m1' : U = {h, a, c} → U' = {h, a, b} → False := fun e e' => by
      rcases hw with r | r
      · exact n1' e e' r
      · rw [e, e'] at side
        have wc : w ≠ c := by rw [r]; exact Ne.symm cd
        rcases side with q | q
        exacts [out a c wa wc q, out a b wa wb q]
    have m2 : U = {h, a, b} → U' = {h, b, d} → False := fun e e' => by
      rcases hw with r | r
      · rw [e, e'] at side
        have wd : w ≠ d := by rw [r]; exact cd
        rcases side with q | q
        exacts [out a b wa wb q, out b d wb wd q]
      · exact n2 e e' r
    have m2' : U = {h, b, d} → U' = {h, a, b} → False := fun e e' => by
      rcases hw with r | r
      · rw [e, e'] at side
        have wd : w ≠ d := by rw [r]; exact cd
        rcases side with q | q
        exacts [out b d wb wd q, out a b wa wb q]
      · exact n2' e e' r
    rcases T.only U (mem U cU mU) bU with r | r | r | r <;>
      rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r' | r'
    all_goals first
      | exact absurd (r.trans r'.symm) cp.1
      | exact (m1 r r').elim
      | exact (m1' r r').elim
      | exact (m2 r r').elim
      | exact (m2' r r').elim
      | (rw [r, r']; linarith)
  have Ead := N.Ead
  have Ebc := N.Ebc
  have x4 := X_triple (v := v) h a d (show [h, a, d].Nodup by simp [ha, hd', ad])
  have x5 := X_triple (v := v) h b c (show [h, b, c].Nodup by simp [hb, hc, bc])
  have x6 := X_triple (v := v) h a c (show [h, a, c].Nodup by simp [ha, hc, ac])
  rcases hw with r | r
  · have nod : [h, c, a, b, d].Nodup := by
      simp [hc, ha, hb, hd', Ne.symm ac, Ne.symm bc, cd, ab, ad, bd]
    have g : Ex v h {h, a, d} ≤ 0 := good a d (by simp [ha, hd', ad])
      (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd', Ne.symm ad, Ne.symm bd]))
      (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd', Ne.symm ad, Ne.symm cd]))
      (tri_ne_of_mem (x := a) (by simp) (by simp [Ne.symm ha, ab, ad]))
      (tri_ne_of_mem (x := a) (by simp) (by simp [Ne.symm ha, ac, ad]))
    rw [r] at hd hlt hP cpl
    refine lemmaPj3 H z (p := h) (w := c) (q := a) (b := b) (c := d) nod lz (h1.mono L) cpl ?_ hd
      hlt hP
    unfold Ex at D le1 le2 g sg lecd big bcd
    linarith
  · have nod : [h, d, a, b, c].Nodup := by
      simp [hd', ha, hb, hc, Ne.symm ad, Ne.symm bd, Ne.symm cd, ab, ac, bc]
    have g : Ex v h {h, b, c} ≤ 0 := good b c (by simp [hb, hc, bc])
      (tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]))
      (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]))
      (tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm bc, cd]))
      (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]))
    rw [r] at hd hlt hP cpl
    refine lemmaPj3 H z (p := h) (w := d) (q := a) (b := b) (c := c) nod lz (h1.mono L) cpl ?_ hd
      hlt hP
    unfold Ex at D le1 le2 g sg lecd big bcd
    linarith

#print axioms four_cut
#print axioms four_pd

end FL

end VNM.Tops
