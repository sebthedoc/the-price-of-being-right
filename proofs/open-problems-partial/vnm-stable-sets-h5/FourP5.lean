import TailG5
import TypeP5

/-!
# The four-cycle with `sigma <= 0`: external side ([40])

Bad triples of `h`: `hab` (the largest), `hac`, `hbd`, `hcd`, with `E_ac + E_bd <= E_ab`.
Pieces: `U` and the lower pieces of type P with `sigma <= 0`, and `Z`.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace P3

theorem lowerF (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ U v h a b c d ∪ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ U v h a b c d ∪ Low v h a b c d, VNM.Dominates v x z := by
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

theorem b1F (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (j : Fin 5) (jh : j ≠ h) (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (zj : z h + z j < v {h, j}) (lz : Lev v h (z h))
    (nt' : ¬ ((j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) ∧
        (j = b ∨ j = c → lv v h + Ex v h {h, b, d} ≤ z h))) :
    ∃ x ∈ U v h a b c d ∪ Low v h a b c d, VNM.Dominates v x z := by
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
  have L := lv_le h _ lz
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  have jm : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
  -- a point of `U` with `rho = 0` at `j`
  have dom : ∀ (x : Fin 5 → ℝ) (k : ℝ), x ∈ U v h a b c d → x h = lv v h + k →
      x j = v {h, j} - (lv v h + k) → h ≠ j → z h - lv v h < k →
      k < v {h, j} - z j - lv v h →
      ∃ x ∈ U v h a b c d ∪ Low v h a b c d, VNM.Dominates v x z := by
    intro x k mx xh xj hj k1 k2
    exact ⟨x, Or.inl mx, dom_pair hj (by rw [xh, xj]; linarith)
      (by rw [xh]; linarith) (by rw [xj]; linarith)⟩
  have pick : ∀ cap : ℝ, z h - lv v h < cap →
      ∃ k, 0 ≤ k ∧ k < cap ∧ z h - lv v h < k ∧ k < v {h, j} - z j - lv v h := by
    intro cap cl
    obtain ⟨k, k1, k2⟩ := exists_between
      (lt_min cl (show z h - lv v h < v {h, j} - z j - lv v h by linarith))
    exact ⟨k, by linarith, k2.trans_le (min_le_left _ _), k1, k2.trans_le (min_le_right _ _)⟩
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

set_option maxHeartbeats 2000000 in
theorem b2F (H : Game v) {h a b c d : Fin 5} (T : BadP v h a b c d)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (zK : z ∉ U v h a b c d ∪ Low v h a b c d)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (lz : Lev v h (z h))
    (uns0 : z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c} ∨
      z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d}) :
    ∃ x ∈ U v h a b c d ∪ Low v h a b c d, VNM.Dominates v x z := by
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
      ∃ x ∈ U v h a b c d ∪ Low v h a b c d, VNM.Dominates v x z := by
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
    refine ⟨x, Or.inl mx, ?_⟩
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
        ∃ x ∈ U v h a b c d ∪ Low v h a b c d, VNM.Dominates v x z := by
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
        ∃ x ∈ U v h a b c d ∪ Low v h a b c d, VNM.Dominates v x z := by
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
  exfalso
  rcases uns0 with q | q
  · exact u1 (by rw [hk0, hsa, he]; exact q)
  · exact u2 (by rw [hk0, hsb, he']; exact q)

end P3

namespace FL

/-- The bad triples of `h` form the four-cycle `ab, ac, bd, cd` with `E_ac + E_bd <= E_ab`. -/
structure FourT (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bab : 0 < Ex v h {h, a, b}
  bac : 0 < Ex v h {h, a, c}
  bbd : 0 < Ex v h {h, b, d}
  bcd : 0 < Ex v h {h, c, d}
  le1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  le2 : Ex v h {h, b, d} ≤ Ex v h {h, a, c}
  sig : Ex v h {h, a, c} + Ex v h {h, b, d} ≤ Ex v h {h, a, b}
  lecd : Ex v h {h, c, d} ≤ Ex v h {h, a, b}
  only : ∀ U ∈ tri h, 0 < Ex v h U →
    U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, b, d} ∨ U = {h, c, d}

/-- The game with `v(hcd)` lowered until `hcd` has excess zero. -/
noncomputable def cut (v : Finset (Fin 5) → ℝ) (h c d : Fin 5) : Finset (Fin 5) → ℝ :=
  fun S => if S = {h, c, d} then v {h, c} + v {h, d} - lv v h else v S

section
variable {h a b c d : Fin 5}

theorem cut_ne {S : Finset (Fin 5)} (q : S ≠ {h, c, d}) : cut v h c d S = v S := if_neg q

theorem ex_cd (n : [h, c, d].Nodup) :
    Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h := by
  unfold Ex; rw [X_triple h c d n]

theorem card_cd (n : [h, a, b, c, d].Nodup) : ({h, c, d} : Finset (Fin 5)).card = 3 := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨-, -, hc, hd⟩, -, -, cd⟩ := n
  exact Finset.card_eq_three.2 ⟨h, c, d, hc, hd, cd, rfl⟩

theorem cut_card (n : [h, a, b, c, d].Nodup) {S : Finset (Fin 5)} (q : S.card ≠ 3) :
    cut v h c d S = v S := cut_ne (fun e => q (e ▸ card_cd n))

theorem cut_pair (n : [h, a, b, c, d].Nodup) {p q : Fin 5} (pq : p ≠ q) :
    cut v h c d {p, q} = v {p, q} := cut_card n (by rw [Finset.card_pair pq]; decide)

/-- `hst` other than `hcd`: `s` or `t` lies in `{a, b}`. -/
theorem cut_tri (n : [h, a, b, c, d].Nodup) {s : Fin 5} (sh : s ≠ h) (sc : s ≠ c) (sd : s ≠ d)
    {S : Finset (Fin 5)} (m : s ∈ S) : cut v h c d S = v S := by
  refine cut_ne (fun e => ?_)
  rw [e] at m
  simp [sh, sc, sd] at m

theorem cut_le (T : FourT v h a b c d) (S : Finset (Fin 5)) : cut v h c d S ≤ v S := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, -, hc, hd⟩, -, -, cd⟩ := n0
  by_cases q : S = {h, c, d}
  · rw [q, cut, if_pos rfl]
    have := T.bcd
    rw [ex_cd (by simp [hc, hd, cd])] at this
    linarith
  · rw [cut_ne q]

structure TNums (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  D : Ex v h {h, a, b} = 3 * (lv v h - fv v h)
  g2 : 2 * lv v h = v {h, c} + v {h, d} + v {h, a, b} - 1
  g0 : 0 ≤ lv v h

theorem tnums (H : Game v) (T : FourT v h a b c d) : TNums v h a b c d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have D := worst_excess h _ (tri_mem h a b nab) (fun U hU => by
    by_cases q : 0 < Ex v h U
    · rcases T.only U hU q with r | r | r | r
      · rw [r]
      · rw [r]; exact T.le1
      · rw [r]; exact T.le2.trans T.le1
      · rw [r]; exact T.lecd
    · exact le_trans (not_lt.1 q) T.bab.le) T.bab
  have f := three_f (v := v) n
  have N := zn H n
  have Eab := N.Eab
  refine ⟨D, by rw [Eab] at D; linarith, N.g0⟩

theorem cut_game (H : Game v) (T : FourT v h a b c d) : Game (cut v h c d) := by
  have n := T.nodup
  have N := tnums H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have c3 := card_cd n
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  refine
    { univ := by rw [cut_card n (by simp)]; exact H.univ
      single := fun i => by rw [cut_card n (by simp)]; exact H.single i
      two := fun S q => by rw [cut_card n (by omega)]; exact H.two S q
      three := fun S q => ?_
      four := fun S q => by rw [cut_card n (by omega)]; exact H.four S q
      empty := by rw [cut_card n (by simp)]; exact H.empty }
  by_cases e : S = {h, c, d}
  · have t := (t_bounds H nab).2
    have hi := (H.three _ c3).2
    have g2 := N.g2
    have g0 := N.g0
    have r := T.bcd
    rw [ex_cd ncd] at r
    rw [e, cut, if_pos rfl]
    constructor <;> linarith
  · rw [cut_ne e]; exact H.three S q

theorem cut_lv (H : Game v) (T : FourT v h a b c d) : lv (cut v h c d) h = lv v h := by
  have n := T.nodup
  have N := tnums H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have pr : ∀ j ∈ Finset.univ.erase h, cut v h c d {h, j} = v {h, j} := fun j hj =>
    cut_pair n (Finset.ne_of_mem_erase hj).symm
  have sum : ∑ j ∈ Finset.univ.erase h, cut v h c d {h, j}
      = ∑ j ∈ Finset.univ.erase h, v {h, j} := Finset.sum_congr rfl pr
  apply le_antisymm
  · refine lv_le h _ ⟨by rw [sum]; exact (lev_lv h).1, fun x y hx hy xy => ?_⟩
    rw [cut_pair n hx.symm, cut_pair n hy.symm]
    have l := (lev_lv (v := v) h).2 x y hx hy xy
    have := cut_le T (Finset.univ \ {x, y})
    linarith
  · have l := (lev_lv (v := cut v h c d) h).2 c d (Ne.symm hc) (Ne.symm hd) cd
    have e : (Finset.univ \ {c, d} : Finset (Fin 5)) = {h, a, b} := by
      have u := univ5 n
      rw [u]
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨r | r | r | r | r, q⟩
        · exact Or.inl r
        · exact Or.inr (Or.inl r)
        · exact Or.inr (Or.inr r)
        · exact absurd (Or.inl r) q
        · exact absurd (Or.inr r) q
      · rintro (r | r | r) <;> subst r
        · exact ⟨Or.inl rfl, by simp [hc, hd]⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp [ac, ad]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [bc, bd]⟩
    rw [e, cut_pair n hc, cut_pair n hd, cut_tri n (Ne.symm ha) ac ad (by simp)] at l
    have g2 := N.g2
    linarith

theorem cut_ex (H : Game v) (T : FourT v h a b c d) {U : Finset (Fin 5)} (q : U ≠ {h, c, d}) :
    Ex (cut v h c d) h U = Ex v h U := by
  have n := T.nodup
  unfold Ex X
  rw [cut_lv H T, cut_ne q]
  congr 2
  exact Finset.sum_congr rfl fun j hj => cut_pair n (Finset.ne_of_mem_erase hj).symm

theorem cut_ex_cd (H : Game v) (T : FourT v h a b c d) : Ex (cut v h c d) h {h, c, d} = 0 := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, -, hc, hd⟩, -, -, cd⟩ := n0
  rw [ex_cd (by simp [hc, hd, cd]), cut_lv H T, cut_pair n hc, cut_pair n hd, cut, if_pos rfl]
  ring

/-- `hab`, `hac`, `hbc` keep their excess. -/
theorem cut_exs (H : Game v) (T : FourT v h a b c d) :
    Ex (cut v h c d) h {h, a, b} = Ex v h {h, a, b} ∧
      Ex (cut v h c d) h {h, a, c} = Ex v h {h, a, c} ∧
      Ex (cut v h c d) h {h, b, d} = Ex v h {h, b, d} := by
  have n := T.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  have ne : ∀ (S : Finset (Fin 5)) (s : Fin 5), s ∈ S → s ≠ h → s ≠ c → s ≠ d → S ≠ {h, c, d} := by
    intro S s m x y z e
    rw [e] at m
    simp [x, y, z] at m
  exact ⟨cut_ex H T (ne _ a (by simp) (Ne.symm ha) ac ad), cut_ex H T (ne _ a (by simp) (Ne.symm ha) ac ad),
    cut_ex H T (ne _ b (by simp) (Ne.symm hb) bc bd)⟩

theorem cut_bad (H : Game v) (T : FourT v h a b c d) : P3.BadP (cut v h c d) h a b c d := by
  obtain ⟨e1, e2, e3⟩ := cut_exs H T
  refine ⟨T.nodup, e1 ▸ T.bab, e2 ▸ T.bac, e3 ▸ T.bbd, by rw [e1, e2]; exact T.le1,
    by rw [e2, e3]; exact T.le2, by rw [e1, e2, e3]; exact T.sig, fun U hU q => ?_⟩
  have ncd : U ≠ {h, c, d} := fun e => by
    rw [e, cut_ex_cd H T] at q; exact lt_irrefl _ q
  rw [cut_ex H T ncd] at q
  rcases T.only U hU q with r | r | r | r
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr r)
  · exact absurd r ncd

theorem cut_imp (T : FourT v h a b c d) :
    VNM.imputations (cut v h c d) = VNM.imputations v := by
  have n := T.nodup
  have e1 : cut v h c d Finset.univ = v Finset.univ := cut_card n (by simp)
  have e2 : ∀ i, cut v h c d {i} = v {i} := fun i => cut_card n (by simp)
  ext x
  simp only [VNM.imputations, Set.mem_setOf_eq, e1, e2]

theorem cut_dom (T : FourT v h a b c d) {x z : Fin 5 → ℝ}
    (q : VNM.Dominates (cut v h c d) x z) : VNM.Dominates v x z := by
  obtain ⟨S, ne, le, gt⟩ := q
  exact ⟨S, ne, le.trans (cut_le T S), gt⟩

theorem cut_U (H : Game v) (T : FourT v h a b c d) :
    P3.U (cut v h c d) h a b c d = P3.U v h a b c d := by
  have n := T.nodup
  obtain ⟨e1, e2, e3⟩ := cut_exs H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, -⟩ := n0
  unfold P3.U
  rw [cut_imp T, e1, e2, e3, cut_lv H T, cut_pair n ha, cut_pair n hb, cut_pair n hc,
    cut_pair n hd]

theorem cut_Low (H : Game v) (T : FourT v h a b c d) :
    P3.Low (cut v h c d) h a b c d = P3.Low v h a b c d := by
  have n := T.nodup
  obtain ⟨e1, e2, e3⟩ := cut_exs H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, -⟩ := n0
  unfold P3.Low
  rw [cut_imp T, e1, e2, e3, cut_lv H T, cut_pair n ha, cut_pair n hb, cut_pair n hc,
    cut_pair n hd]

theorem cut_arm (T : FourT v h a b c d) {t : ℝ} (q : Arm v h t) : Arm (cut v h c d) h t := by
  intro u uh
  rw [cut_pair T.nodup (Ne.symm uh), cut_card T.nodup (by simp)]
  exact q u uh

theorem zdata (H : Game v) (T : FourT v h a b c d)
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c}) :
    ZData v h a b c d := by
  have n := T.nodup
  have N := zn H n
  have Nt := tnums H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have D := Nt.D
  have good : ∀ s t : Fin 5, [h, s, t].Nodup → ({h, s, t} : Finset (Fin 5)) ≠ {h, a, b} →
      ({h, s, t} : Finset (Fin 5)) ≠ {h, a, c} → ({h, s, t} : Finset (Fin 5)) ≠ {h, b, d} →
      ({h, s, t} : Finset (Fin 5)) ≠ {h, c, d} → Ex v h {h, s, t} ≤ 0 :=
    fun s t m n1 n2 n3 n4 => by
      by_contra q
      rcases T.only _ (tri_mem h s t m) (not_le.1 q) with r | r | r | r
      exacts [n1 r, n2 r, n3 r, n4 r]
  have gad : Ex v h {h, a, d} ≤ 0 := good a d (by simp [ha, hd, ad])
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]))
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm cd]))
    (tri_ne_of_mem (x := a) (by simp) (by simp [Ne.symm ha, ab, ad]))
    (tri_ne_of_mem (x := a) (by simp) (by simp [Ne.symm ha, ac, ad]))
  have gbc : Ex v h {h, b, c} ≤ 0 := good b c (by simp [hb, hc, bc])
    (tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]))
    (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]))
    (tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm bc, cd]))
    (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]))
  have S : ∀ s p q r : Fin 5, [h, s, p, q, r].Nodup → Pn v h s ≤ v {h, s} →
      v {h, s, p} + v {h, s, q} + v {h, s, r} - 1 ≤ 2 * v {h, s} := by
    intro s p q r m h5
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨-, -, ⟨pq, pr⟩, qr⟩ := m0
    unfold Pn at h5
    rw [univ_pair m, sum3 (fun j => v {h, s, j}) p q r (by simp [pq, pr, qr])] at h5
    linarith
  have Sa := S a b c d n h5a
  have Sb := S b a c d (by
    simp [ha, hb, hc, hd, Ne.symm ab, cd, ac, ad, bc, bd]) h5b
  have Sc := S c a b d (by
    simp [ha, hb, hc, hd, Ne.symm ac, Ne.symm bc, cd, ab, ad, bd]) h5c
  have e1 : v {h, c, a} = v {h, a, c} := by rw [Finset.pair_comm]
  have e2 : v {h, c, b} = v {h, b, c} := by rw [Finset.pair_comm]
  have e3 : v {h, b, a} = v {h, a, b} := by rw [Finset.pair_comm]
  have f := N.f
  have Eab := N.Eab
  have Eac := N.Eac
  have Ead := N.Ead
  have Ebc := N.Ebc
  have Ebd := N.Ebd
  have Ecd := N.Ecd
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have bac := T.bac
  have bbd := T.bbd
  have sig := T.sig
  refine ⟨n, D, T.bcd, lecd, le1, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 4000000 in
/-- (L), (B1), (B2), (B3) for the four-cycle with `sigma <= 0`: `U`, the lower pieces of type P and `Z`. -/
theorem props_four (H : Game v) (T : FourT v h a b c d) (h1 : Arm v h (lv v h))
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c}) :
    Props v h (P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d) := by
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
  -- the dominators found in the lowered game
  have back : ∀ z : Fin 5 → ℝ, (∃ x ∈ P3.U (cut v h c d) h a b c d ∪
        P3.Low (cut v h c d) h a b c d, VNM.Dominates (cut v h c d) x z) →
      ∃ x ∈ (P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d) ∪ VNM.core v,
        VNM.Dominates v x z := by
    rintro z ⟨x, xm, q⟩
    rw [cut_U H T, cut_Low H T] at xm
    exact ⟨x, Or.inl (Or.inl xm), cut_dom T q⟩
  have zfin : ∀ (z x : Fin 5 → ℝ), x ∈ ZK v h a b c d → VNM.Dominates v x z →
      ∃ x ∈ (P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d) ∪ VNM.core v,
        VNM.Dominates v x z := fun z x xm q => ⟨x, Or.inl (Or.inr xm), q⟩
  refine ⟨fun z hz zK _ nl => ?_, ?_, ?_, ?_⟩
  · -- (L)
    refine back z (P3.lowerF H' T' z (imp'.symm ▸ hz) (fun q => zK (Or.inl ?_))
      (fun l => nl ((lev_lv h).mono (lv' ▸ lv_le h _ l))))
    rwa [cut_U H T, cut_Low H T] at q
  · -- (B1)
    intro j jh z hz zK _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have m' : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    have pj : cut v h c d {h, j} = v {h, j} := cut_pair n (Ne.symm jh)
    by_cases tri : (j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) ∧
        (j = b ∨ j = c → lv v h + Ex v h {h, b, d} ≤ z h)
    swap
    · refine back z (P3.b1F H' T' j jh z (imp'.symm ▸ hz) (by rw [pj]; exact zj) (lev' _ lz) ?_)
      obtain ⟨-, e2, e3⟩ := cut_exs H T
      rw [lv', e2, e3]
      exact tri
    obtain ⟨ca, cb⟩ := tri
    have thr : lv v h + Ex v h {h, c, d} ≤ z h → Thr v h j (z h) := by
      intro big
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
    have zr : z h < lv v h + Ex v h {h, c, d} := not_le.1 fun q => nt (thr q)
    have bcd := T.bcd
    have zj0 := z0 j
    have fin : ∀ (y : ℝ) (x : Fin 5 → ℝ), x ∈ ZK v h a b c d → x h = y → x j = v {h, j} - y →
        z h < y → y < v {h, j} - z j →
        ∃ x ∈ (P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d) ∪ VNM.core v,
          VNM.Dominates v x z := by
      intro y x xm xh xj y1 y4
      refine zfin z x xm (dom_pair (p := h) (q := j) (Ne.symm jh) ?_ ?_ ?_)
      all_goals linarith
    obtain ⟨y, y1, y2⟩ := exists_between
      (lt_min zr (show z h < v {h, j} - z j by linarith))
    have y3 := y2.trans_le (min_le_left _ _)
    have y4 := y2.trans_le (min_le_right _ _)
    have sa := Z.sa
    have sb := Z.sb
    have sc := Z.sc
    have sd := Z.sd
    have X1 := Z.X1
    have bac := T.bac
    have bbd := T.bbd
    have le1 := T.le1
    have le2 := T.le2
    have sg := T.sig
    have Ead : Ex v h {h, a, d} ≤ 0 := by linarith
    have Ebc : Ex v h {h, b, c} ≤ 0 := by linarith
    rcases m' with r | r | r | r
    · have big := ca (Or.inl r)
      obtain ⟨x, xm, e1, e2, -⟩ := mem_Z H Z (y - lv v h) 0 (y - lv v h + Ex v h {h, a, c})
        (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
    · have big := cb (Or.inl r)
      obtain ⟨x, xm, e1, -, e3, -⟩ := mem_Z H Z (y - lv v h) (Ex v h {h, a, b} + (y - lv v h))
        (y - lv v h - Ex v h {h, b, d}) (by linarith) (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
    · have big := cb (Or.inr r)
      obtain ⟨x, xm, e1, -, -, e4, -⟩ := mem_Z H Z (y - lv v h)
        (Ex v h {h, a, c} + (y - lv v h)) 0
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
    · have big := ca (Or.inr r)
      obtain ⟨mx, hmx⟩ : ∃ w, w = max 0 (y - lv v h + Ex v h {h, a, d}) := ⟨_, rfl⟩
      have mx0 : 0 ≤ mx := hmx ▸ le_max_left _ _
      have mx1 : y - lv v h + Ex v h {h, a, d} ≤ mx := hmx ▸ le_max_right _ _
      have mx2 : mx ≤ Ex v h {h, a, b} - Ex v h {h, b, d} := by
        rw [hmx]; exact max_le (by linarith) (by linarith)
      have mx3 : mx ≤ y - lv v h := by rw [hmx]; exact max_le (by linarith) (by linarith)
      obtain ⟨x, xm, e1, -, -, -, e5⟩ := mem_Z H Z (y - lv v h) mx (2 * (y - lv v h))
        (by linarith) (by linarith) mx0 (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have L := lv_le h _ (lz h)
    have P2' : ∀ p q : Fin 5, p ≠ q → cut v h c d {p, q} ≤ z p + z q := fun p q pq => by
      rw [cut_pair n pq]; exact P2 p q pq
    by_cases uns : z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c} ∨
        z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d}
    · refine back z (P3.b2F H' T' z (imp'.symm ▸ hz)
        (fun q => zK (Or.inl (by rwa [cut_U H T, cut_Low H T] at q))) P2' (lev' _ (lz h)) ?_)
      obtain ⟨-, e2, e3⟩ := cut_exs H T
      rw [lv', e2, e3, cut_pair n ha, cut_pair n hb]
      exact uns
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
    · obtain ⟨x, xm, xd⟩ := Z_upper H Z z hz (fun q => zK (Or.inr q)) L zr (P2 h a ha)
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

end

/-! ### Witness -/

/-- In hundredths: pairs 30, triple `012` 55, `013`, `024` and `034` 53, the others 45,
four-sets 70. -/
def fn4 (S : Finset (Fin 5)) : ℕ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 30
  else if S.card = 3 then (if S = {0, 1, 2} then 55
    else if S = {0, 1, 3} ∨ S = {0, 2, 4} ∨ S = {0, 3, 4} then 53 else 45)
  else if S.card = 4 then 70 else 100

noncomputable def fv4 (S : Finset (Fin 5)) : ℝ := (fn4 S : ℝ) / 100

theorem fn4_bounds : ∀ S : Finset (Fin 5),
    (S.card = 1 → fn4 S = 0) ∧ (S.card = 2 → fn4 S = 30) ∧
    (S.card = 3 → 45 ≤ fn4 S ∧ fn4 S ≤ 55) ∧ (S.card = 4 → fn4 S = 70) := by decide

theorem fn4_h5 : ∀ p q : Fin 5, p ≠ q →
    ∑ j ∈ Finset.univ \ {p, q}, fn4 {p, q, j} ≤ 100 + 2 * fn4 {p, q} := by decide

theorem f4_val (S : Finset (Fin 5)) (k : ℕ) (h : fn4 S = k) : fv4 S = k / 100 := by
  unfold fv4; rw [h]

theorem f4_game : Game fv4 where
  univ := by rw [f4_val _ 100 (by decide)]; norm_num
  single i := by rw [f4_val _ 0 ((fn4_bounds _).1 rfl)]; norm_num
  two S h := by rw [f4_val _ 30 ((fn4_bounds S).2.1 h)]; norm_num
  three S h := by
    have q := (fn4_bounds S).2.2.1 h
    unfold fv4
    have a : (45:ℝ) ≤ fn4 S := by exact_mod_cast q.1
    have b : (fn4 S : ℝ) ≤ 55 := by exact_mod_cast q.2
    constructor <;> linarith
  four S h := by rw [f4_val _ 70 ((fn4_bounds S).2.2.2 h)]; norm_num
  empty := by rw [f4_val _ 0 (by decide)]; norm_num

/-- The hypotheses can hold: player `0` has a four-cycle with `sigma < 0`, and `props_four` applies to it. -/
theorem witnessFour : Game fv4 ∧ H5 fv4 ∧ FourT fv4 0 1 2 3 4 ∧
    ∃ Kh : Set (Fin 5 → ℝ), Props fv4 0 Kh := by
  have h5 : H5 fv4 := by
    intro p q h
    have : ((∑ j ∈ Finset.univ \ {p, q}, fn4 {p, q, j} : ℕ) : ℝ) ≤ 100 + 2 * fn4 {p, q} := by
      exact_mod_cast fn4_h5 p q h
    rw [Nat.cast_sum] at this
    unfold Pn fv4
    rw [← Finset.sum_div]
    linarith
  have two : ∀ p q : Fin 5, p ≠ q → fv4 {p, q} = 30/100 := fun p q h =>
    f4_val _ 30 ((fn4_bounds _).2.1 (Finset.card_pair h))
  have rows : Lev fv4 0 (3/40) := by
    refine ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two 0 j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le := (f4_game.three _ c).2
      rw [two 0 x hx.symm, two 0 y hy.symm]; linarith
  have l : lv fv4 0 = 3/40 := by
    refine le_antisymm (lv_le 0 _ rows) ?_
    have := arm_le_lv (v := fv4) (h := 0) (j := 1) (k := 2) (x := 3) (y := 4) (by decide)
    rw [two 0 3 (by decide), two 0 4 (by decide), f4_val {0, 1, 2} 55 (by decide)] at this
    exact le_trans (by norm_num) this
  have exv : ∀ (x y : Fin 5) (k : ℕ), [(0:Fin 5), x, y].Nodup → fn4 {0, x, y} = k →
      Ex fv4 0 {0, x, y} = (k:ℝ)/100 - 21/40 := by
    intro x y k nd e
    have nd0 := nd
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at nd0
    unfold Ex
    rw [X_triple _ _ _ nd, f4_val _ k e, two 0 x nd0.1.1, two 0 y nd0.1.2, l]
    ring
  have e1 := exv 1 2 55 (by decide) (by decide)
  have e2 := exv 1 3 53 (by decide) (by decide)
  have e3 := exv 2 4 53 (by decide) (by decide)
  have e4 := exv 3 4 53 (by decide) (by decide)
  have bad : ∀ U : Finset (Fin 5), U.card = 3 → 0 ∈ U → fn4 U = 45 ∨
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 4} ∨ U = {0, 3, 4} := by decide
  have XU : ∀ U ∈ tri 0, Ex fv4 0 U = fv4 U - 60/100 + lv fv4 0 := by
    intro U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two 0 j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  have T : FourT fv4 0 1 2 3 4 := by
    refine ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e3]; norm_num,
      by rw [e4]; norm_num, by rw [e1, e2]; norm_num, le_of_eq (by rw [e2, e3]),
      by rw [e1, e2, e3]; norm_num, by rw [e4, e1]; norm_num, fun U hU q => ?_⟩
    have hU' := hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU'
    rcases bad U hU'.1.2 hU'.2 with b | b
    · rw [XU U hU, f4_val U 45 b, l] at q
      norm_num at q
    · exact b
  have arm : Arm fv4 0 (lv fv4 0) := by
    intro u hu
    have four : fv4 (Finset.univ.erase u) = 70/100 := by
      have : ∀ u : Fin 5, fn4 (Finset.univ.erase u) = 70 := by decide
      exact f4_val _ 70 (this u)
    rw [four, two 0 u hu.symm, l]
    norm_num
  exact ⟨f4_game, h5, T, _, props_four f4_game T arm (h5 0 1 (by decide)) (h5 0 2 (by decide))
    (h5 0 3 (by decide))⟩

end FL

end VNM.Tops

#print axioms VNM.Tops.FL.props_four
#print axioms VNM.Tops.FL.witnessFour
