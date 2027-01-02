import TwoBad5

/-!
# Type K ([14] with [11] and Lemma Z [30]), own-piece stability [24]

Two bad triples `hab` and `hcd`, `E_cd <= E_ab`. The pieces are the arm on `hab` and the set `Z`.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- `hab` is bad and has the largest excess at `h`. This is all that the arm needs. -/
structure Worst (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bad : 0 < Ex v h {h, a, b}
  max : ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b}

/-- The numbers of an arm: `g = (w_c + w_d + t - 1) / 2`, `s2 = g - Delta > 0`, `s2 < g`. -/
theorem worstNums (H : Game v) {h a b c d : Fin 5} (A : Worst v h a b c d) :
    2 * lv v h = v {h, c} + v {h, d} + v {h, a, b} - 1 ∧
    0 < v {h, a} + v {h, b} - v {h, a, b} ∧
    v {h, a} + v {h, b} - v {h, a, b} < lv v h := by
  have n := A.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
  have mT := tri_mem h a b n3
  have w := worst_excess h _ mT A.max A.bad
  have f := three_f (v := v) n
  have b0 := A.bad
  unfold Ex at w b0
  rw [X_triple h a b n3] at w b0
  have w1 := w_bounds H ha
  have w2 := w_bounds H hb
  have t := t_bounds H n3
  refine ⟨by linarith, by linarith [w1.1, w2.1, t.2], by linarith⟩

set_option maxHeartbeats 2000000 in
theorem worst_L (H : Game v) {h a b c d : Fin 5} (A : Worst v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ ArmA v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ ArmA v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
  intro z hz zK nl
  have n := A.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
  obtain ⟨g2, s0, sg⟩ := worstNums H A
  obtain ⟨g, hg⟩ : ∃ g, g = lv v h := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = v {h, a} + v {h, b} - v {h, a, b} := ⟨_, rfl⟩
  rw [← hg] at g2 sg
  rw [← hs] at s0 sg
  have zg : z h < g := by
    rw [hg]; exact not_le.1 fun q => nl ((lev_lv h).mono q)
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z a + z b + z c + z d = 1 := by
    rw [← sum5 z n, hz.1, H.univ]
  have g0 : g ≤ 2/15 := hg ▸ lv_small H h
  have wa := w_bounds H ha
  have wb := w_bounds H hb
  have wc := w_bounds H hc
  have wd := w_bounds H hd
  have tt := t_bounds H n3
  -- a point of the arm from its coordinates at h, a, b
  have mem : ∀ p q r : ℝ, p + q + r = v {h, a, b} → 0 ≤ p → 0 ≤ q → 0 ≤ r →
      ((s ≤ p ∧ p ≤ g ∧ q ≤ v {h, a} - s ∧ r ≤ v {h, b} - s) ∨
        (p ≤ s ∧ q = v {h, a} - p ∧ r = v {h, b} - s)) →
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) ∈ ArmA v h a b c d ∧
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) h = p ∧
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) a = q ∧
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) b = r ∧
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) c = v {h, c} - g ∧
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) d = v {h, d} - g := by
    intro p q r sum p0 q0 r0 part
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n p q r (v {h, c} - g) (v {h, d} - g)
    refine ⟨⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith) (by rw [e1]; exact p0)
      (by rw [e2]; exact q0) (by rw [e3]; exact r0) (by rw [e4]; linarith [wc.1])
      (by rw [e5]; linarith [wd.1]), ?_, ?_, ?_, ?_⟩, e1, e2, e3, e4, e5⟩
    · rw [e4, hg]
    · rw [e5, hg]
    · rw [e1, e2, e3]; exact sum
    · rw [e1, e2, e3, ← hs, ← hg]; exact part
  -- the point at the level
  have P1 := mem g (v {h, a} - s - (g - s) / 2) (v {h, b} - s - (g - s) / 2)
    (by linarith) (by linarith) (by linarith [wa.1]) (by linarith [wb.1])
    (Or.inl ⟨sg.le, le_rfl, by linarith, by linarith⟩)
  obtain ⟨M, e1, e2, e3, e4, e5⟩ := P1
  by_cases cc : z c < v {h, c} - g
  · exact ⟨_, Or.inl M, dom_pair hc (by rw [e1, e4]; linarith) (by rw [e1]; exact zg)
      (by rw [e4]; exact cc)⟩
  by_cases dd : z d < v {h, d} - g
  · exact ⟨_, Or.inl M, dom_pair hd (by rw [e1, e5]; linarith) (by rw [e1]; exact zg)
      (by rw [e5]; exact dd)⟩
  have cc' := not_lt.1 cc
  have dd' := not_lt.1 dd
  have zT : z h + z a + z b ≤ v {h, a, b} := by linarith
  -- z on the arm
  have onArm : z h + z a + z b = v {h, a, b} →
      ((s ≤ z h ∧ z h ≤ g ∧ z a ≤ v {h, a} - s ∧ z b ≤ v {h, b} - s) ∨
        (z h ≤ s ∧ z a = v {h, a} - z h ∧ z b = v {h, b} - s)) → False := by
    intro sum part
    apply zK
    have ec : z c = v {h, c} - g := by linarith
    have ed : z d = v {h, d} - g := by linarith
    refine ⟨hz, by rw [← hg]; exact ec, by rw [← hg]; exact ed, sum, ?_⟩
    rw [← hs, ← hg]; exact part
  by_cases low : z h < s
  · by_cases za : z a < v {h, a} - z h
    · obtain ⟨p, p1, p2⟩ := exists_between
        (lt_min low (show z h < v {h, a} - z a by linarith))
      have ps := p2.trans_le (min_le_left _ _)
      have pa := p2.trans_le (min_le_right _ _)
      obtain ⟨M, e1, e2, -⟩ := mem p (v {h, a} - p) (v {h, b} - s) (by linarith)
        (le_trans (z0 h) p1.le) (by linarith [z0 a]) (by linarith [wb.1])
        (Or.inr ⟨ps.le, rfl, rfl⟩)
      exact ⟨_, Or.inl M, dom_pair ha (by rw [e1, e2]; linarith) (by rw [e1]; exact p1)
        (by rw [e2]; linarith)⟩
    have za' := not_lt.1 za
    have zb : z b ≤ v {h, b} - s := by linarith
    rcases eq_or_lt_of_le zb with eq | lt
    · exact absurd (onArm (by linarith) (Or.inr ⟨low.le, by linarith, eq⟩)) id
    obtain ⟨M, e1, -, e3, -⟩ := mem s (v {h, a} - s) (v {h, b} - s) (by linarith)
      s0.le (by linarith [wa.1]) (by linarith [wb.1]) (Or.inr ⟨le_rfl, rfl, rfl⟩)
    exact ⟨_, Or.inl M, dom_pair hb (by rw [e1, e3]; linarith) (by rw [e1]; exact low)
      (by rw [e3]; exact lt)⟩
  have high := not_lt.1 low
  by_cases za : z a < v {h, a} - s
  · by_cases zb : z b < v {h, b} - s
    · rcases eq_or_lt_of_le zT with eq | lt
      · exact absurd (onArm eq (Or.inl ⟨high, zg.le, za.le, zb.le⟩)) id
      -- a point of the arm above `z` on `h a b`
      obtain ⟨D, hD⟩ : ∃ D, D = v {h, a, b} - (z h + z a + z b) := ⟨_, rfl⟩
      have D0 : 0 < D := by linarith
      obtain ⟨R, hR⟩ : ∃ R, R = D + (lv v h - s) := ⟨_, rfl⟩
      rw [← hg] at hR
      have R0 : 0 < R := by linarith
      obtain ⟨r, hr⟩ : ∃ r, r = D / R := ⟨_, rfl⟩
      have r0 : 0 < r := hr ▸ div_pos D0 R0
      have r1 : r < 1 := by rw [hr, div_lt_one R0]; linarith
      have rR : r * R = D := by rw [hr]; field_simp
      have up : ∀ x u : ℝ, x < u → x < x + r * (u - x) ∧ x + r * (u - x) ≤ u := fun x u q => by
        have e0 : 0 < u - x := by linarith only [q]
        have e1 := mul_pos r0 e0
        have e2 := mul_le_of_le_one_left e0.le r1.le
        constructor <;> linarith only [e1, e2]
      have u1 := up _ _ zg
      have u2 := up _ _ za
      have u3 := up _ _ zb
      obtain ⟨M, e1, e2, e3, -⟩ := mem (z h + r * (g - z h)) (z a + r * (v {h, a} - s - z a))
        (z b + r * (v {h, b} - s - z b)) (by
          have : r * (g - z h) + r * (v {h, a} - s - z a) + r * (v {h, b} - s - z b) = D := by
            rw [← rR, hR]
            have : v {h, a, b} = v {h, a} + v {h, b} - s := by linarith
            rw [hD, this]; ring
          linarith)
        (by linarith [z0 h]) (by linarith [z0 a]) (by linarith [z0 b])
        (Or.inl ⟨by linarith, u1.2, u2.2, u3.2⟩)
      exact ⟨_, Or.inl M, dom_triple n3 (by rw [e1, e2, e3]; linarith [M.2.2.2.1, e1, e2, e3])
        (by rw [e1]; exact u1.1) (by rw [e2]; exact u2.1) (by rw [e3]; exact u3.1)⟩
    · have zb' := not_lt.1 zb
      have le : z h + z a ≤ v {h, a} := by linarith
      rcases eq_or_lt_of_le le with eq | lt
      · exact absurd (onArm (by linarith) (Or.inl ⟨high, zg.le, za.le, by linarith⟩)) id
      obtain ⟨p, p1, p2⟩ := exists_between
        (lt_min zg (show z h < v {h, a} - z a by linarith))
      have pg' := p2.trans_le (min_le_left _ _)
      have pa := p2.trans_le (min_le_right _ _)
      obtain ⟨M, e1, e2, -⟩ := mem p (v {h, a} - p) (v {h, b} - s) (by linarith)
        (le_trans (z0 h) p1.le) (by linarith [z0 a]) (by linarith [wb.1])
        (Or.inl ⟨by linarith, pg'.le, by linarith, le_rfl⟩)
      exact ⟨_, Or.inl M, dom_pair ha (by rw [e1, e2]; linarith) (by rw [e1]; exact p1)
        (by rw [e2]; linarith)⟩
  · have za' := not_lt.1 za
    have le : z h + z b ≤ v {h, b} := by linarith
    rcases eq_or_lt_of_le le with eq | lt
    · exact absurd (onArm (by linarith)
        (Or.inl ⟨high, zg.le, by linarith, by linarith⟩)) id
    obtain ⟨p, p1, p2⟩ := exists_between
      (lt_min zg (show z h < v {h, b} - z b by linarith))
    have pg' := p2.trans_le (min_le_left _ _)
    have pb := p2.trans_le (min_le_right _ _)
    obtain ⟨M, e1, -, e3, -⟩ := mem p (v {h, a} - s) (v {h, b} - p) (by linarith)
      (le_trans (z0 h) p1.le) (by linarith [wa.1]) (by linarith [z0 b])
      (Or.inl ⟨by linarith, pg'.le, le_rfl, by linarith⟩)
    exact ⟨_, Or.inl M, dom_pair hb (by rw [e1, e3]; linarith) (by rw [e1]; exact p1)
      (by rw [e3]; linarith)⟩

/-- Exactly two bad triples at `h`, `hab` and `hcd`, with `E_cd <= E_ab`. -/
structure TypeK (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bab : 0 < Ex v h {h, a, b}
  bcd : 0 < Ex v h {h, c, d}
  le : Ex v h {h, c, d} ≤ Ex v h {h, a, b}
  only : ∀ U ∈ tri h, 0 < Ex v h U → U = {h, a, b} ∨ U = {h, c, d}

theorem TypeK.worst {h a b c d : Fin 5} (T : TypeK v h a b c d) : Worst v h a b c d :=
  ⟨T.nodup, T.bab, fun U hU => by
    by_cases q : 0 < Ex v h U
    · rcases T.only U hU q with rfl | rfl
      · exact le_rfl
      · exact T.le
    · exact le_trans (not_lt.1 q) T.bab.le⟩

/-- The piece `Z`: `g <= x_h <= g + E_cd`, the four pairs `hj` held, `x(hab) = v(hab)` and the four
mixed triples held. -/
def ZK (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ lv v h ≤ x h ∧ x h ≤ lv v h + Ex v h {h, c, d} ∧
    v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b ∧ v {h, c} ≤ x h + x c ∧ v {h, d} ≤ x h + x d ∧
    x h + x a + x b = v {h, a, b} ∧
    v {h, a, c} ≤ x h + x a + x c ∧ v {h, a, d} ≤ x h + x a + x d ∧
    v {h, b, c} ≤ x h + x b + x c ∧ v {h, b, d} ≤ x h + x b + x d}

def KK (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  ArmA v h a b c d ∪ ZK v h a b c d

/-- The numbers of type K. -/
structure KNums (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  D : Ex v h {h, a, b} = 3 * (lv v h - fv v h)
  Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h
  Ecd : Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h
  f : 3 * fv v h = v {h, a} + v {h, b} + v {h, c} + v {h, d} - 1
  Eac : v {h, a, c} - v {h, a} - v {h, c} + lv v h ≤ 0
  Ead : v {h, a, d} - v {h, a} - v {h, d} + lv v h ≤ 0
  Ebc : v {h, b, c} - v {h, b} - v {h, c} + lv v h ≤ 0
  Ebd : v {h, b, d} - v {h, b} - v {h, d} + lv v h ≤ 0
  rD : Ex v h {h, c, d} ≤ Ex v h {h, a, b}
  r0 : 0 < Ex v h {h, c, d}
  room : lv v h + Ex v h {h, c, d} ≤ 13 / 50
  g0 : 0 ≤ lv v h

theorem knums (H : Game v) {h a b c d : Fin 5} (T : TypeK v h a b c d) : KNums v h a b c d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have E : ∀ s t : Fin 5, [h, s, t].Nodup →
      Ex v h {h, s, t} = v {h, s, t} - v {h, s} - v {h, t} + lv v h := fun s t m => by
    unfold Ex; rw [X_triple h s t m]
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have mixed : ∀ s t : Fin 5, [h, s, t].Nodup → ({h, s, t} : Finset (Fin 5)) ≠ {h, a, b} →
      ({h, s, t} : Finset (Fin 5)) ≠ {h, c, d} →
      v {h, s, t} - v {h, s} - v {h, t} + lv v h ≤ 0 := fun s t m n1 n2 => by
    rw [← E s t m]
    by_contra q
    rcases T.only _ (tri_mem h s t m) (not_le.1 q) with r | r
    · exact n1 r
    · exact n2 r
  have ne : ∀ (s t p q x : Fin 5), x ∈ ({h, s, t} : Finset (Fin 5)) →
      x ∉ ({h, p, q} : Finset (Fin 5)) → ({h, s, t} : Finset (Fin 5)) ≠ {h, p, q} :=
    fun _ _ _ _ x m nm e => nm (e ▸ m)
  have D := worst_excess h _ (tri_mem h a b nab) T.worst.max T.bab
  have w1 := w_bounds H ha
  have w2 := w_bounds H hb
  have w3 := w_bounds H hc
  have w4 := w_bounds H hd
  have t1 := t_bounds H ncd
  have g1 := lv_small H h
  have f := three_f (v := v) n
  have gf : fv v h ≤ lv v h := lv_nonneg_delta n
  have g0 : 0 ≤ lv v h := by linarith [w1.1, w2.1, w3.1, w4.1]
  refine ⟨D, E a b nab, E c d ncd, f, ?_, ?_, ?_, ?_, T.le, T.bcd, ?_, g0⟩
  · exact mixed a c (by simp [ha, hc, ac]) (ne _ _ _ _ c (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]))
      (ne _ _ _ _ a (by simp) (by simp [Ne.symm ha, ac, ad]))
  · exact mixed a d (by simp [ha, hd, ad]) (ne _ _ _ _ d (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]))
      (ne _ _ _ _ a (by simp) (by simp [Ne.symm ha, ac, ad]))
  · exact mixed b c (by simp [hb, hc, bc]) (ne _ _ _ _ c (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]))
      (ne _ _ _ _ b (by simp) (by simp [Ne.symm hb, bc, bd]))
  · exact mixed b d (by simp [hb, hd, bd]) (ne _ _ _ _ d (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]))
      (ne _ _ _ _ b (by simp) (by simp [Ne.symm hb, bc, bd]))
  · rw [E c d ncd]; linarith [w3.1, w4.1, t1.2]

/-- A point of `Z` from `k = x_h - g`, `ra = rho_a`, `rc = rho_c`. -/
theorem mem_ZK (H : Game v) {h a b c d : Fin 5} (T : TypeK v h a b c d) (k ra rc : ℝ)
    (k0 : 0 ≤ k) (kr : k ≤ Ex v h {h, c, d}) (ra0 : 0 ≤ ra)
    (raD : ra ≤ Ex v h {h, a, b} + k) (rc0 : 0 ≤ rc) (rck : rc ≤ 2 * k)
    (ac : v {h, a, c} - v {h, a} - v {h, c} + lv v h + k ≤ ra + rc)
    (ad : v {h, a, d} - v {h, a} - v {h, d} + lv v h + k ≤ ra + (2 * k - rc))
    (bc : v {h, b, c} - v {h, b} - v {h, c} + lv v h + k ≤ Ex v h {h, a, b} + k - ra + rc)
    (bd : v {h, b, d} - v {h, b} - v {h, d} + lv v h + k ≤
      Ex v h {h, a, b} + k - ra + (2 * k - rc)) :
    ∃ x ∈ ZK v h a b c d, x h = lv v h + k ∧ x a = v {h, a} + ra - (lv v h + k) ∧
      x b = v {h, b} + (Ex v h {h, a, b} + k - ra) - (lv v h + k) ∧
      x c = v {h, c} + rc - (lv v h + k) ∧ x d = v {h, d} + (2 * k - rc) - (lv v h + k) := by
  have N := knums H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, -⟩ := n0
  have w1 := w_bounds H ha
  have w2 := w_bounds H hb
  have w3 := w_bounds H hc
  have w4 := w_bounds H hd
  have room := N.room
  have g0 := N.g0
  have D := N.D
  have Eab := N.Eab
  have f := N.f
  obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n (lv v h + k) (v {h, a} + ra - (lv v h + k))
    (v {h, b} + (Ex v h {h, a, b} + k - ra) - (lv v h + k)) (v {h, c} + rc - (lv v h + k))
    (v {h, d} + (2 * k - rc) - (lv v h + k))
  refine ⟨_, ⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith) (by rw [e1]; linarith)
    (by rw [e2]; linarith) (by rw [e3]; linarith) (by rw [e4]; linarith) (by rw [e5]; linarith),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, e1, e2, e3, e4, e5⟩
  all_goals simp only [e1, e2, e3, e4, e5]
  all_goals linarith

/-- (L) for type K: the arm on `hab`. -/
theorem lower_K (H : Game v) {h a b c d : Fin 5} (T : TypeK v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ KK v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ KK v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
  intro z hz zK nl
  obtain ⟨x, x1, x2⟩ := worst_L H T.worst z hz (fun q => zK (Or.inl q)) nl
  exact ⟨x, x1.elim (fun q => Or.inl (Or.inl q)) Or.inr, x2⟩

/-- The violated mixed row `hac` of 30.1 (iii). The other three rows follow by relabelling. -/
theorem mixed_dom (H : Game v) {h a b c d : Fin 5} (T : TypeK v h a b c d) (z : Fin 5 → ℝ)
    (k0 : lv v h ≤ z h) (kr : z h < lv v h + Ex v h {h, c, d})
    (pa : v {h, a} ≤ z h + z a)
    (pc : v {h, c} ≤ z h + z c)
    (sab : (z h + z a - v {h, a}) + (z h + z b - v {h, b}) = Ex v h {h, a, b} + (z h - lv v h))
    (s1 : z h + z a + z b + z c + z d = 1)
    (vio : z h + z a + z c < v {h, a, c}) :
    ∃ x ∈ ZK v h a b c d, VNM.Dominates v x z := by
  have N := knums H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have D := N.D
  have Eab := N.Eab
  have f := N.f
  have rD := N.rD
  have Eac := N.Eac
  have Ead := N.Ead
  have Ebc := N.Ebc
  have Ebd := N.Ebd
  obtain ⟨η, η0, η1⟩ : ∃ η : ℝ, 0 < η ∧
      (4 * η ≤ lv v h + Ex v h {h, c, d} - z h ∧
       4 * η ≤ v {h, a, c} - z h - z a - z c) := by
    refine ⟨min (lv v h + Ex v h {h, c, d} - z h) (v {h, a, c} - z h - z a - z c) / 4,
      ?_, ?_, ?_⟩
    · have := lt_min (show 0 < lv v h + Ex v h {h, c, d} - z h by linarith)
        (show 0 < v {h, a, c} - z h - z a - z c by linarith)
      linarith
    · have := min_le_left (lv v h + Ex v h {h, c, d} - z h) (v {h, a, c} - z h - z a - z c)
      linarith
    · have := min_le_right (lv v h + Ex v h {h, c, d} - z h) (v {h, a, c} - z h - z a - z c)
      linarith
  obtain ⟨η1, η2⟩ := η1
  obtain ⟨x, xm, e1, e2, e3, e4, e5⟩ := mem_ZK H T (z h - lv v h + η)
    (z h + z a - v {h, a} + 2 * η)
    ((z h - lv v h + η) + (v {h, a, c} - v {h, a} - v {h, c} + lv v h)
      - (z h + z a - v {h, a} + 2 * η))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨x, xm, dom_triple (p := h) (q := a) (r := c) (by simp [ha, hc, ac]) ?_ ?_ ?_ ?_⟩
  all_goals simp only [e1, e2, e4]
  all_goals linarith

/-- Lemma Z, (B2): all pairs `hj` held and `g <= z_h < g + E_cd`. -/
theorem upper_dom (H : Game v) {h a b c d : Fin 5} (T : TypeK v h a b c d) (z : Fin 5 → ℝ)
    (hz : z ∈ VNM.imputations v) (zK : z ∉ KK v h a b c d)
    (k0 : lv v h ≤ z h) (kr : z h < lv v h + Ex v h {h, c, d})
    (pa : v {h, a} ≤ z h + z a) (pb : v {h, b} ≤ z h + z b)
    (pc : v {h, c} ≤ z h + z c) (pd : v {h, d} ≤ z h + z d) :
    ∃ x ∈ ZK v h a b c d, VNM.Dominates v x z := by
  have N := knums H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have D := N.D
  have Eab := N.Eab
  have Ecd := N.Ecd
  have f := N.f
  have rD := N.rD
  have Eac := N.Eac
  have Ead := N.Ead
  have Ebc := N.Ebc
  have Ebd := N.Ebd
  have s1 : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  rcases lt_trichotomy ((z h + z a - v {h, a}) + (z h + z b - v {h, b}))
    (Ex v h {h, a, b} + (z h - lv v h)) with lt | eq | gt
  · obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ 4 * η ≤ lv v h + Ex v h {h, c, d} - z h ∧
        4 * η ≤ Ex v h {h, a, b} + (z h - lv v h)
          - ((z h + z a - v {h, a}) + (z h + z b - v {h, b})) := by
      have p1 : 0 < lv v h + Ex v h {h, c, d} - z h := by linarith
      have p2 : 0 < Ex v h {h, a, b} + (z h - lv v h)
          - ((z h + z a - v {h, a}) + (z h + z b - v {h, b})) := by linarith
      obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ lv v h + Ex v h {h, c, d} - z h ∧ m ≤ _ :=
        ⟨_, lt_min p1 p2, min_le_left _ _, min_le_right _ _⟩
      exact ⟨m / 4, by linarith, by linarith, by linarith⟩
    obtain ⟨x, xm, e1, e2, e3, e4, e5⟩ := mem_ZK H T (z h - lv v h + η)
      (z h + z a - v {h, a} + 2 * η) (z h - lv v h + η)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨x, xm, dom_triple (p := h) (q := a) (r := b) (by simp [ha, hb, ab]) ?_ ?_ ?_ ?_⟩
    all_goals simp only [e1, e2, e3]
    all_goals linarith
  · by_cases hac : v {h, a, c} ≤ z h + z a + z c
    swap
    · exact mixed_dom H T z k0 kr pa pc eq s1 (not_le.1 hac)
    have swap_ab : TypeK v h b a c d := by
      have e : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
      exact ⟨by simp [ha, hb, hc, hd, Ne.symm ab, ac, ad, bc, bd, cd], by rw [e]; exact T.bab,
        T.bcd, by rw [e]; exact T.le, by rw [e]; exact T.only⟩
    have swap_cd : ∀ p q : Fin 5, TypeK v h p q c d → TypeK v h p q d c := by
      intro p q T'
      have e : ({h, d, c} : Finset (Fin 5)) = {h, c, d} := by rw [Finset.pair_comm]
      have m := T'.nodup
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at m
      obtain ⟨⟨hp, hq, hc', hd'⟩, ⟨pq, pc', pd'⟩, ⟨qc, qd⟩, cd'⟩ := m
      exact ⟨by simp [hp, hq, hc', hd', pq, pc', pd', qc, qd, Ne.symm cd'], T'.bab,
        by rw [e]; exact T'.bcd, by rw [e]; exact T'.le, by rw [e]; exact T'.only⟩
    -- the relabelled sets `Z` are the same set
    have Zab : ZK v h b a c d = ZK v h a b c d := by
      have e : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
      ext x
      simp only [ZK, Set.mem_ofPred_eq, e]
      constructor <;> rintro ⟨i, l, u, p1, p2, p3, p4, q, r1, r2, r3, r4⟩ <;>
        exact ⟨i, l, u, p2, p1, p3, p4, by linarith, r3, r4, r1, r2⟩
    have Zcd : ∀ p q : Fin 5, ZK v h p q d c = ZK v h p q c d := by
      intro p q
      have e : ({h, d, c} : Finset (Fin 5)) = {h, c, d} := by rw [Finset.pair_comm]
      ext x
      simp only [ZK, Set.mem_ofPred_eq, e]
      constructor <;> rintro ⟨i, l, u, p1, p2, p3, p4, q, r1, r2, r3, r4⟩ <;>
        exact ⟨i, l, u, p1, p2, p4, p3, q, r2, r1, r4, r3⟩
    have ecd : ({h, d, c} : Finset (Fin 5)) = {h, c, d} := by rw [Finset.pair_comm]
    have eab : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
    by_cases had : v {h, a, d} ≤ z h + z a + z d
    swap
    · obtain ⟨x, xm, xd⟩ := mixed_dom H (swap_cd _ _ T) z k0 (by rw [ecd]; exact kr) pa pd eq
        (by linarith) (not_le.1 had)
      exact ⟨x, Zcd a b ▸ xm, xd⟩
    by_cases hbc : v {h, b, c} ≤ z h + z b + z c
    swap
    · obtain ⟨x, xm, xd⟩ := mixed_dom H swap_ab z k0 kr pb pc (by rw [eab]; linarith)
        (by linarith) (not_le.1 hbc)
      exact ⟨x, Zab ▸ xm, xd⟩
    by_cases hbd : v {h, b, d} ≤ z h + z b + z d
    swap
    · obtain ⟨x, xm, xd⟩ := mixed_dom H (swap_cd _ _ swap_ab) z k0 (by rw [ecd]; exact kr) pb pd
        (by rw [eab]; linarith) (by linarith) (not_le.1 hbd)
      exact ⟨x, Zab ▸ Zcd b a ▸ xm, xd⟩
    exact absurd (Or.inr ⟨hz, k0, kr.le, pa, pb, pc, pd, by linarith, hac, had, hbc, hbd⟩) zK
  · obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ 4 * η ≤ lv v h + Ex v h {h, c, d} - z h ∧
        4 * η ≤ 2 * (z h - lv v h)
          - ((z h + z c - v {h, c}) + (z h + z d - v {h, d})) := by
      have p1 : 0 < lv v h + Ex v h {h, c, d} - z h := by linarith
      have p2 : 0 < 2 * (z h - lv v h)
          - ((z h + z c - v {h, c}) + (z h + z d - v {h, d})) := by linarith
      obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ lv v h + Ex v h {h, c, d} - z h ∧ m ≤ _ :=
        ⟨_, lt_min p1 p2, min_le_left _ _, min_le_right _ _⟩
      exact ⟨m / 4, by linarith, by linarith, by linarith⟩
    obtain ⟨x, xm, e1, e2, e3, e4, e5⟩ := mem_ZK H T (z h - lv v h + η)
      (z h - lv v h + η) (z h + z c - v {h, c} + 2 * η)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨x, xm, dom_triple (p := h) (q := c) (r := d) (by simp [hc, hd, cd]) ?_ ?_ ?_ ?_⟩
    all_goals simp only [e1, e4, e5]
    all_goals linarith

/-- The four hypotheses of `gluing` for a player of type K. -/
theorem propsK (H : Game v) {h a b c d : Fin 5} (T : TypeK v h a b c d)
    (h1 : Arm v h (lv v h)) : Props v h (KK v h a b c d) := by
  have N := knums H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have D := N.D
  have Eab := N.Eab
  have Ecd := N.Ecd
  have f := N.f
  have rD := N.rD
  have Eac := N.Eac
  have Ead := N.Ead
  have Ebc := N.Ebc
  have Ebd := N.Ebd
  -- at or above `g + E_cd` every triple is safe
  have big : ∀ U U' : Finset (Fin 5), U ∈ tri h → U' ∈ tri h → U ≠ U' → 0 < Ex v h U →
      0 < Ex v h U' → Ex v h U + Ex v h U' = Ex v h {h, a, b} + Ex v h {h, c, d} := by
    intro U U' m m' ne p p'
    rcases T.only U m p with rfl | rfl <;> rcases T.only U' m' p' with rfl | rfl
    · exact absurd rfl ne
    · rfl
    · exact add_comm _ _
    · exact absurd rfl ne
  have le_D : ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b} := T.worst.max
  refine ⟨fun z hz zK _ nl => lower_K H T z hz zK nl, ?_, ?_, ?_⟩
  · -- (B1)
    intro j jh z hz zK _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have ze : z h < lv v h + Ex v h {h, c, d} := by
      by_contra q
      refine nt ⟨lz, h1.mono L, fun U U' cU mU cU' mU' cp => ?_⟩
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
      have s := big U U' (mem U cU mU) (mem U' cU' mU') cp.1 bU bU'
      unfold Ex at s D Eab Ecd
      unfold Ex at q
      linarith
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    obtain ⟨y, y1, y2⟩ := exists_between
      (lt_min ze (show z h < v {h, j} - z j by linarith))
    have y3 := y2.trans_le (min_le_left _ _)
    have y4 := y2.trans_le (min_le_right _ _)
    have zj0 := z0 j
    have fin : ∀ x ∈ ZK v h a b c d, x h = y → x j = v {h, j} - y →
        ∃ x ∈ KK v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
      intro x xm xh xj
      refine ⟨x, Or.inl (Or.inr xm), dom_pair (p := h) (q := j) (Ne.symm jh) ?_ ?_ ?_⟩
      all_goals linarith
    rcases m with r | r | r | r | r
    · exact absurd r jh
    · obtain ⟨x, xm, e1, e2, -⟩ := mem_ZK H T (y - lv v h) 0 (y - lv v h)
        (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · obtain ⟨x, xm, e1, -, e3, -⟩ := mem_ZK H T (y - lv v h) (Ex v h {h, a, b} + (y - lv v h))
        (y - lv v h) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · obtain ⟨x, xm, e1, -, -, e4, -⟩ := mem_ZK H T (y - lv v h) (y - lv v h) 0
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · obtain ⟨x, xm, e1, -, -, -, e5⟩ := mem_ZK H T (y - lv v h) (y - lv v h) (2 * (y - lv v h))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
  · -- (B2)
    intro S Sc hS z hz zK _ P2 l _ ns
    have L := lv_le h _ (l h)
    have ze : z h < lv v h + Ex v h {h, c, d} := by
      by_contra q
      have mem : ∀ s t : Fin 5, [h, s, t].Nodup → ({h, s, t} : Finset (Fin 5)) ∈ tri h :=
        fun s t m => tri_mem h s t m
      -- any two different triples through `h` keep the sum of their excesses low
      have two : ∀ U U' : Finset (Fin 5), U ∈ tri h → U' ∈ tri h → U ≠ U' →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) + (z h - lv v h) := by
        intro U U' m m' ne
        have a1 := le_D U m
        have a2 := le_D U' m'
        have r0 := N.r0
        by_cases p : 0 < Ex v h U
        swap
        · linarith [not_lt.1 p]
        by_cases p' : 0 < Ex v h U'
        swap
        · linarith [not_lt.1 p']
        rw [big U U' m m' ne p p']
        linarith
      have ne : ∀ (s t p q x : Fin 5), x ∈ ({h, s, t} : Finset (Fin 5)) →
          x ∉ ({h, p, q} : Finset (Fin 5)) → ({h, s, t} : Finset (Fin 5)) ≠ {h, p, q} :=
        fun _ _ _ _ x m nm e => nm (e ▸ m)
      refine ns (safe_of_excess h1 z (l h) S Sc hS (fun j k a' o m _ => ?_)
        (fun j k a' o m _ => ?_) (fun j k a' o m _ => ?_))
      all_goals
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at m
        obtain ⟨⟨hj, hk, ha', ho⟩, ⟨jk, ja, jo⟩, ⟨ka, ko⟩, ao⟩ := m
      · exact two _ _ (mem j k (by simp [hj, hk, jk])) (mem a' o (by simp [ha', ho, ao]))
          (ne _ _ _ _ j (by simp) (by simp [Ne.symm hj, ja, jo]))
      · have := P2 h j hj
        have := two _ _ (mem j k (by simp [hj, hk, jk])) (mem j o (by simp [hj, ho, jo]))
          (ne _ _ _ _ k (by simp) (by simp [Ne.symm hk, Ne.symm jk, ko]))
        linarith
      · exact two _ _ (mem j a' (by simp [hj, ha', ja])) (mem k o (by simp [hk, ho, ko]))
          (ne _ _ _ _ j (by simp) (by simp [Ne.symm hj, jk, jo]))
    obtain ⟨x, xm, xd⟩ := upper_dom H T z hz zK L ze (P2 h a ha) (P2 h b hb) (P2 h c hc)
      (P2 h d hd)
    exact ⟨x, Or.inl (Or.inr xm), xd⟩
  · -- (B3)
    intro t ht z _ _ _ l _ _ _ c'
    have a1 := h1 t (Ne.symm ht)
    have L' := lv_le h _ (l h)
    rw [Finset.pair_comm] at c'
    linarith

/-! ## Own-piece stability, section [24] -/

set_option maxHeartbeats 2000000 in
theorem ownK (H : Game v) {h a b c d : Fin 5} (T : TypeK v h a b c d) :
    OwnStable v h (KK v h a b c d) := by
  intro x hx y hy S hS le gt
  have N := knums H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  obtain ⟨g2, s0, sg⟩ := worstNums H T.worst
  have xs : ∑ i, x i = 1 := by
    rcases hx with q | q | q
    · rw [q.1.1, H.univ]
    · rw [q.1.1, H.univ]
    · rw [q.1.1, H.univ]
  have ys : ∑ i, y i = 1 := by
    rcases hy with q | q
    · rw [q.1.1, H.univ]
    · rw [q.1.1, H.univ]
  rw [sum5 x n] at xs
  rw [sum5 y n] at ys
  -- on the arm, `x_a >= w_a - x_h`
  have arm_a : ∀ u ∈ ArmA v h a b c d, v {h, a} - u h ≤ u a := by
    intro u hu
    rcases hu.2.2.2.2 with ⟨-, -, -, q⟩ | ⟨-, q, -⟩
    · have := hu.2.2.2.1; linarith
    · linarith
  -- above the level: core and `Z`
  have high : x ∈ VNM.core v ∨ x ∈ ZK v h a b c d → lv v h ≤ x h ∧ v {h, a, b} ≤ x h + x a + x b := by
    rintro (q | q)
    · refine ⟨core_level H q h, ?_⟩
      have := q.2 {h, a, b}
      rwa [sum3 x h a b nab] at this
    · exact ⟨q.2.1, q.2.2.2.2.2.2.2.1.ge⟩
  have split : x ∈ ArmA v h a b c d ∨ (x ∈ VNM.core v ∨ x ∈ ZK v h a b c d) := by
    rcases hx with q | q | q
    exacts [Or.inr (Or.inl q), Or.inl q, Or.inr (Or.inr q)]
  -- `x_c + x_d <= 1 - v(hab)`
  have cd_le : x c + x d ≤ 1 - v {h, a, b} := by
    rcases split with q | q
    · have := q.2.1; have := q.2.2.1; linarith
    · have := (high q).2; linarith
  rcases hS with bad | ⟨yl, j, jh, rfl⟩
  · rw [bads, Finset.mem_filter] at bad
    have yab : y h + y a + y b = v {h, a, b} := by
      rcases hy with q | q
      · exact q.2.2.2.1
      · exact q.2.2.2.2.2.2.2.1
    rcases T.only S bad.1 bad.2 with e | e <;> subst e
    · rw [sum3 x h a b nab] at le
      have g1 := gt h (by simp)
      have g2' := gt a (by simp)
      have g3 := gt b (by simp)
      linarith
    · have g2' := gt c (by simp)
      have g3 := gt d (by simp)
      have ycd : y c + y d = 1 - v {h, a, b} := by linarith
      linarith
  have hj : h ≠ j := (Ne.symm jh)
  rw [Finset.sum_pair hj] at le
  have gh := gt h (by simp)
  have gj := gt j (by simp)
  have yarm : y ∈ ArmA v h a b c d := by
    rcases hy with q | q
    · exact q
    · exact absurd q.2.1 (not_le.2 yl)
  obtain ⟨-, yc, yd, yT, ypart⟩ := yarm
  -- `x` is on the arm once it is below the level
  have below : x h < lv v h → x ∈ ArmA v h a b c d := fun q => by
    rcases split with r | r
    · exact r
    · exact absurd (high r).1 (not_le.2 q)
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  have ya : v {h, a} - y h ≤ y a := by
    rcases ypart with ⟨-, -, -, q⟩ | ⟨-, q, -⟩ <;> linarith
  rcases m with r | r | r | r | r
  · exact absurd r jh
  · rw [r] at gj le; linarith
  · rw [r] at gj le
    rcases le_or_gt (v {h, a} + v {h, b} - v {h, a, b}) (y h) with hi | lo
    · have : v {h, b} - y h ≤ y b := by
        rcases ypart with ⟨-, -, q, -⟩ | ⟨p, q, r'⟩
        · linarith
        · linarith
      linarith
    · have yb : y b = v {h, b} - (v {h, a} + v {h, b} - v {h, a, b}) := by
        rcases ypart with ⟨p, -⟩ | ⟨-, -, q⟩
        · linarith
        · exact q
      have xs' : x h < v {h, a} + v {h, b} - v {h, a, b} := by linarith
      have xa := below (xs'.trans sg)
      rcases xa.2.2.2.2 with ⟨p, -⟩ | ⟨-, -, q⟩
      · linarith
      · linarith
  · rw [r] at gj le
    have xl : x h < lv v h := by linarith
    have := (below xl).2.1
    linarith
  · rw [r] at gj le
    have xl : x h < lv v h := by linarith
    have := (below xl).2.2.1
    linarith

/-! ## Witness: a game with a player of type K

Pairs .3, triples .5 except `012` and `034` at .55, four-sets .7. Player 0 is of type K, the
others are of type A. -/

def kn (S : Finset (Fin 5)) : ℕ :=
  if S.card = 2 then 30 else if S.card = 3 then (if S = {0, 1, 2} ∨ S = {0, 3, 4} then 55 else 50)
  else if S.card = 4 then 70 else if S.card = 5 then 100 else 0

noncomputable def kv (S : Finset (Fin 5)) : ℝ := kn S / 100

theorem kn_two : ∀ p q : Fin 5, p ≠ q → kn {p, q} = 30 := by decide

theorem kn_four : ∀ u : Fin 5, kn (Finset.univ.erase u) = 70 := by decide

theorem kn_three : ∀ U : Finset (Fin 5), U.card = 3 →
    kn U = 50 ∨ (kn U = 55 ∧ (U = {0, 1, 2} ∨ U = {0, 3, 4})) := by decide

theorem kregion : Game kv := by
  have val : ∀ (S : Finset (Fin 5)) (k : ℕ), kn S = k → kv S = k / 100 := by
    intro S k h; unfold kv; rw [h]
  refine ⟨?_, fun i => ?_, fun S c => ?_, fun S c => ?_, fun S c => ?_, ?_⟩
  · rw [val _ 100 (by decide)]; norm_num
  · rw [val _ 0 (by simp [kn])]; norm_num
  · rw [val _ 30 (by simp [kn, c])]; norm_num
  · rcases kn_three S c with q | q
    · rw [val _ 50 q]; norm_num
    · rw [val _ 55 q.1]; norm_num
  · rw [val _ 70 (by simp [kn, c])]; norm_num
  · rw [val _ 0 (by decide)]; norm_num

theorem witnessK : (∀ p q : Fin 5, p ≠ q → Pn kv p q ≤ kv {p, q}) ∧ TypeK kv 0 1 2 3 4 ∧
    ∃ Kh : Fin 5 → Set (Fin 5 → ℝ), Kh 0 = KK kv 0 1 2 3 4 ∧
    ∀ z ∈ VNM.imputations kv, z ∉ VNM.core kv ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core kv ∪ ⋃ h, Kh h, VNM.Dominates kv x z := by
  have val : ∀ (S : Finset (Fin 5)) (k : ℕ), kn S = k → kv S = k / 100 := by
    intro S k h; unfold kv; rw [h]
  have two : ∀ p q : Fin 5, p ≠ q → kv {p, q} = 30/100 := fun p q h => val _ 30 (kn_two p q h)
  have X0 : ∀ h : Fin 5, ∀ U ∈ tri h, Ex kv h U = kv U - 60/100 + lv kv h := by
    intro h U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  have up : ∀ h : Fin 5, lv kv h ≤ 3/40 := by
    intro h
    refine lv_le h _ ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le := (kregion.three _ c).2
      rw [two h x hx.symm, two h y hy.symm]; linarith
  have lo : ∀ h : Fin 5, 0 ≤ lv kv h := fun h => by
    refine le_trans ?_ (le_max_left _ _)
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  have h1 : ∀ h : Fin 5, Arm kv h (lv kv h) := fun h u hu => by
    rw [two h u hu.symm, val _ 70 (kn_four u)]
    have := lo h
    norm_num
    linarith
  have sp : ∀ h j k x y : Fin 5, [h, j, k, x, y].Nodup → kn {h, j, k} = 55 →
      lv kv h = 3/40 := by
    intro h j k x y n s
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨-, -, hx, hy⟩, -⟩ := n0
    have a := arm_le_lv (v := kv) n
    rw [two h x hx, two h y hy, val _ 55 s] at a
    refine le_antisymm (up h) (le_trans (by norm_num) a)
  have badj : ∀ h : Fin 5, ∀ U ∈ tri h, 0 < Ex kv h U → U = {0, 1, 2} ∨ U = {0, 3, 4} := by
    intro h U hU b
    rw [X0 h U hU] at b
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    rcases kn_three U hU.1.2 with q | q
    · rw [val U 50 q] at b
      have := up h
      norm_num at b
      linarith
    · exact q.2
  have isbad : ∀ h : Fin 5, ∀ U ∈ tri h, kn U = 55 → lv kv h = 3/40 → Ex kv h U = 1/40 := by
    intro h U hU s l
    rw [X0 h U hU, val U 55 s, l]; norm_num
  have l0 := sp 0 1 2 3 4 (by decide) (by decide)
  have l1 := sp 1 0 2 3 4 (by decide) (by decide)
  have l2 := sp 2 0 1 3 4 (by decide) (by decide)
  have l3 := sp 3 0 4 1 2 (by decide) (by decide)
  have l4 := sp 4 0 3 1 2 (by decide) (by decide)
  have T0 : TypeK kv 0 1 2 3 4 := by
    have e2 := isbad 0 {0, 1, 2} (by decide) (by decide) l0
    have e3 := isbad 0 {0, 3, 4} (by decide) (by decide) l0
    exact ⟨by decide, by rw [e2]; norm_num, by rw [e3]; norm_num, by rw [e2, e3],
      fun U hU b => badj 0 U hU b⟩
  have A : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup → ({h, a, b} : Finset (Fin 5)) ∈ tri h →
      kn {h, a, b} = 55 → lv kv h = 3/40 →
      (∀ U ∈ tri h, U = {0, 1, 2} ∨ U = {0, 3, 4} → U = {h, a, b}) → TypeA kv h a b c d := by
    intro h a b c d n m s l only
    have e := isbad h _ m s l
    exact ⟨n, by rw [e]; norm_num, fun U hU q => only U hU (badj h U hU q)⟩
  have A1 : TypeA kv 1 0 2 3 4 := A 1 0 2 3 4 (by decide) (by decide) (by decide) l1 (by decide)
  have A2 : TypeA kv 2 0 1 3 4 := A 2 0 1 3 4 (by decide) (by decide) (by decide) l2 (by decide)
  have A3 : TypeA kv 3 0 4 1 2 := A 3 0 4 1 2 (by decide) (by decide) (by decide) l3 (by decide)
  have A4 : TypeA kv 4 0 3 1 2 := A 4 0 3 1 2 (by decide) (by decide) (by decide) l4 (by decide)
  have h5 : ∀ p q : Fin 5, p ≠ q → Pn kv p q ≤ kv {p, q} := by
    have key : ∀ p q : Fin 5, p ≠ q → ∑ j ∈ Finset.univ \ {p, q}, kn {p, q, j} ≤ 160 := by decide
    intro p q pq
    have k : ((∑ j ∈ Finset.univ \ {p, q}, kn {p, q, j} : ℕ) : ℝ) ≤ 160 := by
      exact_mod_cast key p q pq
    rw [Nat.cast_sum] at k
    unfold Pn kv
    rw [← Finset.sum_div, ← kv, two p q pq]
    linarith
  refine ⟨h5, T0, ![KK kv 0 1 2 3 4, ArmA kv 1 0 2 3 4, ArmA kv 2 0 1 3 4, ArmA kv 3 0 4 1 2,
    ArmA kv 4 0 3 1 2], rfl, external_of_props kregion h5 _ fun h => ?_⟩
  fin_cases h
  · exact propsK kregion T0 (h1 0)
  · exact propsA kregion A1 (h1 1)
  · exact propsA kregion A2 (h1 2)
  · exact propsA kregion A3 (h1 3)
  · exact propsA kregion A4 (h1 4)

#print axioms propsK
#print axioms ownK
#print axioms witnessK

end VNM.Tops
