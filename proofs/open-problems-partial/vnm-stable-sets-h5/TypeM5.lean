import TypeK5

/-!
# Type M ([M]): bad `hab` (the largest), `hac`, `hcd`

Pieces: `W` of [13] for (hab, hac), the lower pieces of [16] on (hab, hac), and `Z` of Lemma Z [30]
for (hab, hcd). Own-piece stability [24].
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- `hab` is a worst triple and `hac` a second bad one. This is all that [16] and [24] need of
(hab, hac). -/
structure WorstTwo (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bac : 0 < Ex v h {h, a, c}
  le : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  max : ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b}

/-! ## The lower pieces, copied from TwoBad5 with the weaker hypothesis -/

theorem numsM (H : Game v) {h a b c d : Fin 5} (T : WorstTwo v h a b c d) :
    Nums (lv v h) (fv v h) (v {h, a}) (v {h, b}) (v {h, c}) (v {h, d}) (v {h, a, b})
      (v {h, a, c}) (3 * (lv v h - fv v h)) (Ex v h {h, a, c}) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
  have n4 : [h, a, c].Nodup := by simp [ha, hc, ac]
  have mT := tri_mem h a b n3
  have w := worst_excess h _ mT T.max (lt_of_lt_of_le T.bac T.le)
  have f := three_f (v := v) n
  have e0 := T.bac
  have eD := T.le
  rw [w] at eD
  have w1 := w_bounds H ha
  have w2 := w_bounds H hb
  have w3 := w_bounds H hc
  have w4 := w_bounds H hd
  have t1 := t_bounds H n3
  have t2 := t_bounds H n4
  have Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h := by
    unfold Ex; rw [X_triple h a b n3]
  have Eac : Ex v h {h, a, c} = v {h, a, c} - v {h, a} - v {h, c} + lv v h := by
    unfold Ex; rw [X_triple h a c n4]
  rw [Eab] at w
  have g2 : 2 * lv v h = v {h, c} + v {h, d} + v {h, a, b} - 1 := by linarith
  have g1 : lv v h ≤ 1/8 := by linarith [w3.2, w4.2, t1.2]
  exact
    { g2 := g2, f3 := f, dD := rfl, De_t := by linarith, De_u := by linarith, e0 := e0,
      eD := eD, s2 := by linarith [w1.1, w2.1, t1.2], gp := by linarith [w1.1],
      gq := by linarith [w2.1], gr := by linarith [w3.1], gs := by linarith [w4.1], g1 := g1,
      H3 := by linarith [w1.1, t1.2, t2.2], pl := w1.1, ql := w2.1, rl := w3.1, sl := w4.1,
      pu := w1.2, qu := w2.2, ru := w3.2, su := w4.2, tl := t1.1, tu := t1.2, ul := t2.1,
      uu := t2.2 }
/-- The chain `s2 <= k* <= f <= k1 <= g`, `k1 >= (s2 + g) / 2`. -/
theorem chainM (H : Game v) {h a b c d : Fin 5} (T : WorstTwo v h a b c d) :
    v {h, a} + v {h, b} - v {h, a, b} ≤ ks v h a b c d ∧ ks v h a b c d ≤ fv v h ∧
    fv v h ≤ k1 v h a b c d ∧ k1 v h a b c d ≤ lv v h ∧
    (v {h, a} + v {h, b} - v {h, a, b} + lv v h) / 2 ≤ k1 v h a b c d ∧
    ks v h a b c d ≤ k1 v h a b c d ∧
    3 * k1 v h a b c d = v {h, a} + v {h, c} - v {h, a, c} + 2 * lv v h ∧
    3 * ks v h a b c d =
      2 * (v {h, a} + v {h, b} - v {h, a, b}) + 2 * lv v h - k1 v h a b c d := by
  have N := numsM H T
  have K : 3 * k1 v h a b c d = v {h, a} + v {h, c} - v {h, a, c} + 2 * lv v h := by
    unfold k1 lam; linarith [N.g2]
  have S : 3 * ks v h a b c d =
      2 * (v {h, a} + v {h, b} - v {h, a, b}) + 2 * lv v h - k1 v h a b c d := by
    unfold ks; linarith [N.f3, N.g2]
  have b1 := N.De_t
  have b2 := N.De_u
  have b3 := N.eD
  have b4 := N.e0
  have b5 := N.dD
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, K, S⟩

/-! ## (L), section [16] -/

set_option maxHeartbeats 4000000 in
theorem lowerM_L (H : Game v) {h a b c d : Fin 5} (T : WorstTwo v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ K2 v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ K2 v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
  intro z hz zK nl
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := numsM H T
  obtain ⟨c1, c2, c3, c4, c5, c6, K, S⟩ := chainM H T
  have zg : z h < lv v h := not_le.1 fun q => nl ((lev_lv h).mono q)
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  -- names for the numbers
  obtain ⟨g, hg⟩ : ∃ g, g = lv v h := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = v {h, a} := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = v {h, b} := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = v {h, c} := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = v {h, d} := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = v {h, a, b} := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = v {h, a, c} := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m, m = k1 v h a b c d := ⟨_, rfl⟩
  obtain ⟨ms, hms⟩ : ∃ m, m = ks v h a b c d := ⟨_, rfl⟩
  obtain ⟨lm, hlm⟩ : ∃ m, m = lam v h a b c d := ⟨_, rfl⟩
  have lmv : lm = u + 1 - t - s := by rw [hlm, hu, ht, hs]; rfl
  rw [← hg] at zg g2 DeT DeU gp gq gr gs g1 c4 c5 K S dD eD
  simp only [← hp, ← hq, ← hr, ← hs, ← ht, ← hu, ← hm1, ← hms] at c1 c2 c3 c4 c5 c6 K S zs DeT DeU s2b gp gq gr gs H3 pl ql rl sl pu qu ru su tl tu ul uu g2 f3
  have mk : ∀ (x : Fin 5 → ℝ), x h + x a + x b + x c + x d = 1 → 0 ≤ x h → 0 ≤ x a → 0 ≤ x b →
      0 ≤ x c → 0 ≤ x d → x ∈ VNM.imputations v := fun x => imp_of H n x
  -- the four lower pieces at a point with given coordinates
  have mS : ∀ x xa : ℝ, m1 ≤ x → x ≤ g → lm - 2 * r + 2 * x ≤ xa → p - x ≤ xa →
      xa ≤ t - g - q + x →
      ∃ P ∈ K2 v h a b c d, P h = x ∧ P a = xa ∧ P b = t - g - xa ∧ P c = r - x ∧
        P d = s - g := by
    intro x xa x1 x2 a1 a2 a3
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n x xa (t - g - xa) (r - x) (s - g)
    refine ⟨_, Or.inl (Or.inl (Or.inl (Or.inr ⟨mk _ (by rw [e1, e2, e3, e4, e5]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))),
      e1, e2, e3, e4, e5⟩
    · rw [e5, hs, hg]
    · rw [e1, e4, ← hr]; ring
    · rw [e1, ← hm1]; exact x1
    · rw [e1, ← hg]; exact x2
    · rw [e2, e4, ← hlm]; linarith
    · rw [e1, e2, ← hp]; linarith
    · rw [e1, e3, ← hq]; linarith
  have mZ : ∀ x xc : ℝ, m1 ≤ x → x ≤ g → r - x ≤ xc → xc ≤ (lm - p + x) / 2 →
      ∃ P ∈ K2 v h a b c d, P h = x ∧ P a = lm - 2 * xc ∧ P b = t - u + g - x + xc ∧
        P c = xc ∧ P d = s - g := by
    intro x xc x1 x2 a1 a2
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n x (lm - 2 * xc) (t - u + g - x + xc) xc (s - g)
    refine ⟨_, Or.inl (Or.inl (Or.inr ⟨mk _ (by rw [e1, e2, e3, e4, e5]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩)),
      e1, e2, e3, e4, e5⟩
    · rw [e5, hs, hg]
    · rw [e2, e4, ← hlm]; ring
    · rw [e1, ← hm1]; exact x1
    · rw [e1, ← hg]; exact x2
    · rw [e1, e4, ← hr]; linarith
    · rw [e1, e2, ← hp]; linarith
  have mM : ∀ x xa : ℝ, ms ≤ x → x ≤ m1 → p - x ≤ xa → xa ≤ t - g + (m1 - x) / 2 - q + x →
      ∃ P ∈ K2 v h a b c d, P h = x ∧ P a = xa ∧ P b = t - g + (m1 - x) / 2 - xa ∧
        P c = r - (m1 + x) / 2 ∧ P d = s - g := by
    intro x xa x1 x2 a1 a2
    obtain ⟨e1, e2, e3, e4, e5⟩ :=
      pt_vals n x xa (t - g + (m1 - x) / 2 - xa) (r - (m1 + x) / 2) (s - g)
    refine ⟨_, Or.inl (Or.inr ⟨mk _ (by rw [e1, e2, e3, e4, e5]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩),
      e1, e2, e3, e4, e5⟩
    · rw [e5, hs, hg]
    · rw [e1, e4, ← hr, ← hm1]; ring
    · rw [e1, ← hms]; exact x1
    · rw [e1, ← hm1]; exact x2
    · rw [e1, e2, ← hp]; linarith
    · rw [e1, e3, ← hq]; linarith
  have mL : ∀ x : ℝ, 0 ≤ x → x ≤ ms →
      ∃ P ∈ K2 v h a b c d, P h = x ∧ P a = p - ms ∧ P b = q - ms ∧
        P c = 1 - x - p - q + 2 * ms - s + g ∧ P d = s - g := by
    intro x x1 x2
    obtain ⟨e1, e2, e3, e4, e5⟩ :=
      pt_vals n x (p - ms) (q - ms) (1 - x - p - q + 2 * ms - s + g) (s - g)
    refine ⟨_, Or.inr ⟨mk _ (by rw [e1, e2, e3, e4, e5]; ring)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), ?_, ?_, ?_, ?_, ?_⟩,
      e1, e2, e3, e4, e5⟩
    · rw [e5, hs, hg]
    · rw [e2, hp, hms]
    · rw [e3, hq, hms]
    · rw [e1]; exact x1
    · rw [e1, ← hms]; exact x2
  -- domination through the pairs and triples
  have viaKa : ∀ P ∈ K2 v h a b c d, z h < P h → z a < P a → P h + P a ≤ p →
      ∃ x ∈ K2 v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair ha (by rw [← hp]; exact x3) x1 x2⟩
  have viaKb : ∀ P ∈ K2 v h a b c d, z h < P h → z b < P b → P h + P b ≤ q →
      ∃ x ∈ K2 v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair hb (by rw [← hq]; exact x3) x1 x2⟩
  have viaKc : ∀ P ∈ K2 v h a b c d, z h < P h → z c < P c → P h + P c ≤ r →
      ∃ x ∈ K2 v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair hc (by rw [← hr]; exact x3) x1 x2⟩
  have viaKd : ∀ P ∈ K2 v h a b c d, z h < P h → z d < P d → P h + P d ≤ s →
      ∃ x ∈ K2 v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair hd (by rw [← hs]; exact x3) x1 x2⟩
  have viaAB : ∀ P ∈ K2 v h a b c d, z h < P h → z a < P a → z b < P b → P h + P a + P b ≤ t →
      ∃ x ∈ K2 v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 x4 =>
    ⟨P, Or.inl m, dom_triple nab (by rw [← ht]; exact x4) x1 x2 x3⟩
  have viaAC : ∀ P ∈ K2 v h a b c d, z h < P h → z a < P a → z c < P c → P h + P a + P c ≤ u →
      ∃ x ∈ K2 v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 x4 =>
    ⟨P, Or.inl m, dom_triple nac (by rw [← hu]; exact x4) x1 x2 x3⟩
  by_cases A : z h < ms
  · -- (A)
    have ms0 : 0 < ms := lt_of_le_of_lt (z0 h) A
    by_cases dd : z d < s - g
    · obtain ⟨P, m, e1, -, -, -, e5⟩ := mL ms ms0.le le_rfl
      exact viaKd P m (by rw [e1]; exact A) (by rw [e5]; exact dd) (by rw [e1, e5]; linarith)
    by_cases aa : z a < p - ms
    · obtain ⟨P, m, e1, e2, -⟩ := mL ms ms0.le le_rfl
      exact viaKa P m (by rw [e1]; exact A) (by rw [e2]; exact aa) (by rw [e1, e2]; linarith)
    by_cases bb : z b < q - ms
    · obtain ⟨P, m, e1, -, e3, -⟩ := mL ms ms0.le le_rfl
      exact viaKb P m (by rw [e1]; exact A) (by rw [e3]; exact bb) (by rw [e1, e3]; linarith)
    by_cases cc : z c < 1 - z h - p - q + 2 * ms - s + g
    · obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min A (show z h < 1 - z c - p - q + 2 * ms - s + g by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, -, e4, -⟩ := mL x (le_trans (z0 h) x1.le) y1.le
      exact viaKc P m (by rw [e1]; exact x1) (by rw [e4]; linarith) (by rw [e1, e4]; linarith)
    exfalso
    apply zK
    have ea : z a = p - ms := by linarith [not_lt.1 aa, not_lt.1 bb, not_lt.1 cc, not_lt.1 dd]
    have eb : z b = q - ms := by linarith [not_lt.1 aa, not_lt.1 bb, not_lt.1 cc, not_lt.1 dd]
    have ed : z d = s - g := by linarith [not_lt.1 aa, not_lt.1 bb, not_lt.1 cc, not_lt.1 dd]
    exact Or.inr ⟨hz, by rw [← hs, ← hg]; exact ed, by rw [← hp, ← hms]; exact ea,
      by rw [← hq, ← hms]; exact eb, z0 h, by rw [← hms]; exact A.le⟩
  have A' := not_lt.1 A
  by_cases B : z h < m1
  · -- (B)
    by_cases dd : z d < s - g
    · obtain ⟨P, m, e1, -, -, -, e5⟩ := mM m1 (p - m1) c6 le_rfl le_rfl (by linarith)
      exact viaKd P m (by rw [e1]; exact B) (by rw [e5]; exact dd) (by rw [e1, e5]; linarith)
    by_cases aa : z a < p - z h
    · obtain ⟨x, x1, x2⟩ := exists_between (lt_min B (show z h < p - z a by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, e2, -⟩ := mM x (p - x) (by linarith) y1.le le_rfl (by linarith)
      exact viaKa P m (by rw [e1]; exact x1) (by rw [e2]; linarith) (by rw [e1, e2]; linarith)
    by_cases bb : z b < q - z h
    · obtain ⟨x, x1, x2⟩ := exists_between (lt_min B (show z h < q - z b by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, e3, -⟩ := mM x (t - g + (m1 - x) / 2 - q + x) (by linarith) y1.le
        (by linarith) le_rfl
      exact viaKb P m (by rw [e1]; exact x1) (by rw [e3]; linarith) (by rw [e1, e3]; linarith)
    by_cases cc : z c < r - (m1 + z h) / 2
    · obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min B (show z h < 2 * (r - z c) - m1 by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, -, e4, -⟩ := mM x (p - x) (by linarith) y1.le le_rfl (by linarith)
      exact viaKc P m (by rw [e1]; exact x1) (by rw [e4]; linarith) (by rw [e1, e4]; linarith)
    have aa' := not_lt.1 aa
    have bb' := not_lt.1 bb
    by_cases abz : z a + z b < t - g + (m1 - z h) / 2
    · obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min B (show z h < 2 * (t - g - z a - z b) + m1 by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨sl', hsl⟩ : ∃ w, w = t - g + (m1 - x) / 2 - z a - z b := ⟨_, rfl⟩
      have sl0 : 0 < sl' := by linarith
      obtain ⟨P, m, e1, e2, e3, -⟩ := mM x (z a + sl' / 2) (by linarith) y1.le (by linarith)
        (by linarith)
      exact viaAB P m (by rw [e1]; exact x1) (by rw [e2]; linarith) (by rw [e3]; linarith)
        (by rw [e1, e2, e3]; linarith)
    exfalso
    apply zK
    have ed : z d = s - g := by linarith [not_lt.1 abz, not_lt.1 cc, not_lt.1 dd]
    have ec : z c = r - (m1 + z h) / 2 := by
      linarith [not_lt.1 abz, not_lt.1 cc, not_lt.1 dd]
    refine Or.inl (Or.inr ⟨hz, by rw [← hs, ← hg]; exact ed, ?_, by rw [← hms]; exact A',
      by rw [← hm1]; exact B.le, by rw [← hp]; linarith, by rw [← hq]; linarith⟩)
    rw [← hr, ← hm1, ec]; ring
  · -- (C)
    have B' := not_lt.1 B
    have half : (p + q - t + g) / 2 ≤ m1 := c5
    by_cases dd : z d < s - g
    · obtain ⟨P, m, e1, -, -, -, e5⟩ := mS g (t - g - q + g) c4 le_rfl (by linarith)
        (by linarith) le_rfl
      exact viaKd P m (by rw [e1]; exact zg) (by rw [e5]; exact dd) (by rw [e1, e5]; linarith)
    by_cases kc : z h + z c < r
    · obtain ⟨x, x1, x2⟩ := exists_between (lt_min zg (show z h < r - z c by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, -, e4, -⟩ := mS x (t - g - q + x) (by linarith) y1.le (by linarith)
        (by linarith) le_rfl
      exact viaKc P m (by rw [e1]; exact x1) (by rw [e4]; linarith) (by rw [e1, e4]; linarith)
    by_cases ka : z h + z a < p
    · obtain ⟨x, x1, x2⟩ := exists_between (lt_min zg (show z h < p - z a by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, e2, -⟩ := mZ x ((lm - p + x) / 2) (by linarith) y1.le (by linarith)
        le_rfl
      exact viaKa P m (by rw [e1]; exact x1) (by rw [e2]; linarith) (by rw [e1, e2]; linarith)
    by_cases kb : z h + z b < q
    · obtain ⟨x, x1, x2⟩ := exists_between (lt_min zg (show z h < q - z b by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, e3, -⟩ := mS x (t - g - q + x) (by linarith) y1.le (by linarith)
        (by linarith) le_rfl
      exact viaKb P m (by rw [e1]; exact x1) (by rw [e3]; linarith) (by rw [e1, e3]; linarith)
    have ka' := not_lt.1 ka
    have kb' := not_lt.1 kb
    have kc' := not_lt.1 kc
    by_cases ac2 : z a + 2 * z c < lm
    · obtain ⟨x, x1, x2⟩ := exists_between zg
      obtain ⟨xc, w1, w2⟩ := exists_between (show z c < (lm - z a) / 2 by linarith)
      obtain ⟨P, m, e1, e2, -, e4, -⟩ := mZ x xc (by linarith) x2.le (by linarith) (by linarith)
      exact viaAC P m (by rw [e1]; exact x1) (by rw [e2]; linarith) (by rw [e4]; exact w1)
        (by rw [e1, e2, e4]; linarith)
    have ac2' := not_lt.1 ac2
    by_cases abz : t - g ≤ z a + z b
    · exfalso
      apply zK
      have ed : z d = s - g := by linarith [not_lt.1 dd]
      have ec : z h + z c = r := by linarith [not_lt.1 dd]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, by rw [← hs, ← hg]; exact ed,
        by rw [← hr]; exact ec, by rw [← hm1]; exact B', by rw [← hg]; exact zg.le,
        by rw [← hlm]; exact ac2', by rw [← hp]; exact ka', by rw [← hq]; exact kb'⟩)))
    have abz' := not_le.1 abz
    by_cases zb : z b < q + g + ((p + r - u) - (p + q - t)) - 2 * z h
    · obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min zg (show z h < (q + g + ((p + r - u) - (p + q - t)) - z b) / 2 by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      have low : max (z a) (max (lm - 2 * r + 2 * x) (p - x)) < min (t - g - z b) (t - g - q + x) := by
        refine max_lt (lt_min (by linarith) (by linarith))
          (max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
      obtain ⟨xa, w1, w2⟩ := exists_between low
      have l1 := (le_max_left _ _).trans_lt w1
      have l2 := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt w1)
      have l3 := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt w1)
      have u1 := w2.trans_le (min_le_left _ _)
      have u2 := w2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, e2, e3, -⟩ := mS x xa (by linarith) y1.le l2.le l3.le u2.le
      exact viaAB P m (by rw [e1]; exact x1) (by rw [e2]; exact l1) (by rw [e3]; linarith)
        (by rw [e1, e2, e3]; linarith)
    have zb' := not_lt.1 zb
    have zaU : z a < lm - 2 * r + 2 * z h := by linarith
    by_cases last : z a + 2 * z b + 2 * z h < t + 1 - u - s + 2 * g
    · obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min zg (show z h < (lm - z a) / 2 - z b + t - u + g by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      have low : max (r - x) (z b + x - t + u - g) < (lm - z a) / 2 :=
        max_lt (by linarith) (by linarith)
      obtain ⟨xc, w1, w2⟩ := exists_between low
      have l1 := (le_max_left _ _).trans_lt w1
      have l2 := (le_max_right _ _).trans_lt w1
      obtain ⟨P, m, e1, e2, e3, e4, -⟩ := mZ x xc (by linarith) y1.le l1.le (by linarith)
      exact viaAB P m (by rw [e1]; exact x1) (by rw [e2]; linarith) (by rw [e3]; linarith)
        (by rw [e1, e2, e3]; linarith)
    exfalso
    apply zK
    have last' := not_lt.1 last
    have ed : z d = s - g := by linarith [not_lt.1 dd]
    have eq : z a + 2 * z c = lm := by linarith [not_lt.1 dd]
    exact Or.inl (Or.inl (Or.inr ⟨hz, by rw [← hs, ← hg]; exact ed, by rw [← hlm]; exact eq,
      by rw [← hm1]; exact B', by rw [← hg]; exact zg.le, by rw [← hr]; exact kc',
      by rw [← hp]; exact ka'⟩))


/-! ## (I1) for `y` in those pieces, copied from TwoBad5 with a wider set of dominators -/

set_option maxHeartbeats 20000000 in
/-- [24.5] to [24.7] for `y` in the pieces of (hab, hac); `x` in the core, in `Z` or in those pieces. -/
theorem ownW (H : Game v) {h a b c d : Fin 5} (T : WorstTwo v h a b c d) (x y : Fin 5 → ℝ)
    (hx : (x ∈ VNM.core v ∨ x ∈ ZK v h a b c d) ∨ x ∈ K2 v h a b c d) (hy : y ∈ K2 v h a b c d)
    (S : Finset (Fin 5)) (hS : (S = {h, a, b} ∨ S = {h, a, c}) ∨
      (y h < lv v h ∧ ∃ j, j ≠ h ∧ S = {h, j}))
    (le : ∑ i ∈ S, x i ≤ v S) (gt : ∀ i ∈ S, y i < x i) : False := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := numsM H T
  obtain ⟨c1, c2, c3, c4, c5, c6, K, Ks⟩ := chainM H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  have lmv : lam v h a b c d = v {h, a, c} + 1 - v {h, a, b} - v {h, d} := rfl
  -- facts on a point of the core or of the pieces
  have imp : ∀ u ∈ VNM.imputations v, u h + u a + u b + u c + u d = 1 ∧ 0 ≤ u h ∧ 0 ≤ u a ∧
      0 ≤ u b ∧ 0 ≤ u c ∧ 0 ≤ u d := fun u hu => by
    have z0 : ∀ i, 0 ≤ u i := fun i => by have := hu.2 i; rwa [H.single] at this
    exact ⟨by rw [← sum5 u n, hu.1, H.univ], z0 _, z0 _, z0 _, z0 _, z0 _⟩
  have pieces : ∀ u ∈ K2 v h a b c d,
      (∃ k al : ℝ, 0 ≤ k ∧ k ≤ Ex v h {h, a, c} ∧ 0 ≤ al ∧ al ≤ Ex v h {h, a, c} - k ∧
        u h = lv v h + k ∧ u d = v {h, d} - u h ∧ u a = v {h, a} + al - u h ∧
        u b = v {h, b} + (3 * (lv v h - fv v h) + (3 * k - Ex v h {h, a, c} - al) / 2) - u h ∧
        u c = v {h, c} + (3 * k + Ex v h {h, a, c} - al) / 2 - u h) ∨
      (u d = v {h, d} - lv v h ∧ u h + u c = v {h, c} ∧ k1 v h a b c d ≤ u h ∧ u h ≤ lv v h ∧
        lam v h a b c d ≤ u a + 2 * u c ∧ v {h, a} ≤ u h + u a ∧ v {h, b} ≤ u h + u b) ∨
      (u d = v {h, d} - lv v h ∧ u a + 2 * u c = lam v h a b c d ∧ k1 v h a b c d ≤ u h ∧
        u h ≤ lv v h ∧ v {h, c} ≤ u h + u c ∧ v {h, a} ≤ u h + u a) ∨
      (u d = v {h, d} - lv v h ∧ u h + 2 * u c = 2 * v {h, c} - k1 v h a b c d ∧
        ks v h a b c d ≤ u h ∧ u h ≤ k1 v h a b c d ∧ v {h, a} ≤ u h + u a ∧
        v {h, b} ≤ u h + u b) ∨
      (u d = v {h, d} - lv v h ∧ u a = v {h, a} - ks v h a b c d ∧
        u b = v {h, b} - ks v h a b c d ∧ 0 ≤ u h ∧ u h ≤ ks v h a b c d) := by
    rintro u ((((⟨-, q⟩ | ⟨-, q⟩) | ⟨-, q⟩) | ⟨-, q⟩) | ⟨-, q⟩)
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr q)))
  have impK : ∀ u ∈ K2 v h a b c d, u ∈ VNM.imputations v := by
    rintro u ((((⟨q, -⟩ | ⟨q, -⟩) | ⟨q, -⟩) | ⟨q, -⟩) | ⟨q, -⟩) <;> exact q
  have Y := pieces y hy
  have Yi := imp y (impK y hy)
  have Xi : x h + x a + x b + x c + x d = 1 ∧ 0 ≤ x h ∧ 0 ≤ x a ∧ 0 ≤ x b ∧ 0 ≤ x c ∧
      0 ≤ x d := imp x (hx.elim (fun q => q.elim (fun r => r.1) (fun r => r.1)) (impK x))
  have core : x ∈ VNM.core v ∨ x ∈ ZK v h a b c d → lv v h ≤ x h ∧ v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b ∧
      v {h, c} ≤ x h + x c ∧ v {h, d} ≤ x h + x d ∧ v {h, a, b} ≤ x h + x a + x b ∧
      v {h, a, c} ≤ x h + x a + x c := by
    rintro (q | q)
    swap
    · exact ⟨q.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1,
        q.2.2.2.2.2.2.2.1.ge, q.2.2.2.2.2.2.2.2.1⟩
    have pr : ∀ j, h ≠ j → v {h, j} ≤ x h + x j := fun j hj => by
      have := q.2 {h, j}; rwa [Finset.sum_pair hj] at this
    have t1 := q.2 {h, a, b}
    have t2 := q.2 {h, a, c}
    rw [sum3 x h a b nab] at t1
    rw [sum3 x h a c nac] at t2
    exact ⟨core_level H q h, pr a ha, pr b hb, pr c hc, pr d hd, t1, t2⟩
  have X := hx.imp core (pieces x)
  have Sc : (S = {h, a, b} ∨ S = {h, a, c}) ∨ (y h < lv v h ∧
      (S = {h, a} ∨ S = {h, b} ∨ S = {h, c} ∨ S = {h, d})) := by
    rcases hS with bad | ⟨yl, j, jh, rfl⟩
    · exact Or.inl bad
    · refine Or.inr ⟨yl, ?_⟩
      have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
      simp only [Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with r | r | r | r | r
      · exact absurd r jh
      all_goals simp [r]
  have gh : y h < x h := by
    refine gt h ?_
    rcases Sc with (r | r) | ⟨-, r | r | r | r⟩ <;> rw [r] <;> simp
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  rw [← he] at Y X DeU e0 eD
  clear hx hy core pieces impK imp hS
  have PT : ∀ j : Fin 5, j ∈ S → y j < x j := gt
  rcases Sc with (rfl | rfl) | ⟨yl, rfl | rfl | rfl | rfl⟩
  all_goals first
    | (rw [sum3 x h a b nab] at le; have g1' := PT a (by simp); have g2' := PT b (by simp))
    | (rw [sum3 x h a c nac] at le; have g1' := PT a (by simp); have g2' := PT c (by simp))
    | (rw [Finset.sum_pair ha] at le; have g1' := PT a (by simp))
    | (rw [Finset.sum_pair hb] at le; have g1' := PT b (by simp))
    | (rw [Finset.sum_pair hc] at le; have g1' := PT c (by simp))
    | (rw [Finset.sum_pair hd] at le; have g1' := PT d (by simp))
  all_goals clear gt PT
  all_goals
    obtain ⟨xs, x0, xa0, xb0, xc0, xd0⟩ := Xi
    obtain ⟨ys, y0, ya0, yb0, yc0, yd0⟩ := Yi
  all_goals
    rcases X with ⟨x1, x2, x3, x4, x5, x6, x7⟩ |
      ⟨k, al, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ | ⟨x1, x2, x3, x4, x5, x6, x7⟩ |
      ⟨x1, x2, x3, x4, x5, x6⟩ | ⟨x1, x2, x3, x4, x5, x6⟩ | ⟨x1, x2, x3, x4, x5⟩ <;>
    rcases Y with ⟨k', al', y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ |
      ⟨y1, y2, y3, y4, y5, y6, y7⟩ | ⟨y1, y2, y3, y4, y5, y6⟩ |
      ⟨y1, y2, y3, y4, y5, y6⟩ | ⟨y1, y2, y3, y4, y5⟩ <;>
    linarith

/-- A point of `W`, `k = x_h - g`. -/
theorem memW (H : Game v) {h a b c d : Fin 5} (T : WorstTwo v h a b c d) (k al : ℝ) (k0 : 0 ≤ k)
    (ke : k ≤ Ex v h {h, a, c}) (al0 : 0 ≤ al) (ale : al ≤ Ex v h {h, a, c} - k) :
    ∃ P ∈ K2 v h a b c d, P h = lv v h + k ∧ P a = v {h, a} + al - (lv v h + k) ∧
      P b = v {h, b} + (3 * (lv v h - fv v h) + (3 * k - Ex v h {h, a, c} - al) / 2)
        - (lv v h + k) ∧
      P c = v {h, c} + (3 * k + Ex v h {h, a, c} - al) / 2 - (lv v h + k) ∧
      P d = v {h, d} - (lv v h + k) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := numsM H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  rw [← he] at DeU e0 eD
  rw [← he] at ke ale ⊢
  obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n (lv v h + k) (v {h, a} + al - (lv v h + k))
    (v {h, b} + (3 * (lv v h - fv v h) + (3 * k - e - al) / 2) - (lv v h + k))
    (v {h, c} + (3 * k + e - al) / 2 - (lv v h + k)) (v {h, d} - (lv v h + k))
  have lv0 : 0 ≤ lv v h := by linarith
  refine ⟨_, Or.inl (Or.inl (Or.inl (Or.inl ⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith)
    (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
    (by rw [e4]; linarith) (by rw [e5]; linarith), k, al, k0, by rw [← he]; exact ke, al0,
    by rw [← he]; exact ale, e1, by rw [e5, e1], by rw [e2, e1], by rw [e3, e1, ← he],
    by rw [e4, e1, ← he]⟩))), e1, e2, e3, e4, e5⟩

/-- [13]: if `k0 + sig_a < e` then a point of `W` dominates `z` through `hab` or `hac`. -/
theorem wdom (H : Game v) {h a b c d : Fin 5} (T : WorstTwo v h a b c d) (z : Fin 5 → ℝ)
    (hz : z ∈ VNM.imputations v) (zK : z ∉ K2 v h a b c d)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (L : lv v h ≤ z h)
    (lt : z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c}) :
    ∃ x ∈ K2 v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := numsM H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  rw [← he] at DeU e0 eD
  rw [← he] at lt
  have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  have mW : ∀ k al : ℝ, 0 ≤ k → k ≤ e → 0 ≤ al → al ≤ e - k →
      ∃ P ∈ K2 v h a b c d, P h = lv v h + k ∧ P a = v {h, a} + al - (lv v h + k) ∧
        P b = v {h, b} + (3 * (lv v h - fv v h) + (3 * k - e - al) / 2) - (lv v h + k) ∧
        P c = v {h, c} + (3 * k + e - al) / 2 - (lv v h + k) ∧
        P d = v {h, d} - (lv v h + k) := fun k al k0 ke al0 ale => by
    rw [he] at ke ale ⊢
    exact memW H T k al k0 ke al0 ale
  obtain ⟨k0, hk0⟩ : ∃ w, w = z h - lv v h := ⟨_, rfl⟩
  obtain ⟨sa, hsa⟩ : ∃ w, w = z h + z a - v {h, a} := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ w, w = z h + z b - v {h, b} := ⟨_, rfl⟩
  obtain ⟨sc, hsc⟩ : ∃ w, w = z h + z c - v {h, c} := ⟨_, rfl⟩
  obtain ⟨sd, hsd⟩ : ∃ w, w = z h + z d - v {h, d} := ⟨_, rfl⟩
  have sa0 : 0 ≤ sa := by rw [hsa]; linarith [P2 h a ha]
  have sb0 : 0 ≤ sb := by rw [hsb]; linarith [P2 h b hb]
  have sc0 : 0 ≤ sc := by rw [hsc]; linarith [P2 h c hc]
  have sd0 : 0 ≤ sd := by rw [hsd]; linarith [P2 h d hd]
  have k00 : 0 ≤ k0 := by linarith
  have lt' : k0 + sa < e := by rw [hk0, hsa]; exact lt
  have total : sa + sb + sc + sd = 3 * (lv v h - fv v h) + 3 * k0 := by linarith
  obtain ⟨Bb, hBb⟩ : ∃ w, w = 3 * (lv v h - fv v h) + (3 * k0 - e - sa) / 2 - sb := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ w, w = (3 * k0 + e - sa) / 2 - sc := ⟨_, rfl⟩
  have sumB : Bb + Bc = sd := by linarith
  have pos : ∀ B : ℝ, 0 < B → ∃ eta : ℝ, 0 < eta ∧ 3 * eta ≤ e - k0 - sa ∧ 3 * eta < B := by
    intro B B0
    obtain ⟨y, y1, y2⟩ := exists_between
      (lt_min (show (0:ℝ) < (e - k0 - sa) / 3 by linarith) (show (0:ℝ) < B / 3 by linarith))
    have a1 := y2.trans_le (min_le_left _ _)
    have a2 := y2.trans_le (min_le_right _ _)
    exact ⟨y, y1, by linarith, by linarith⟩
  by_cases pb : 0 < Bb
  · obtain ⟨eta, eta0, eta1, eta2⟩ := pos Bb pb
    obtain ⟨P, m, e1, e2, e3, -, -⟩ := mW (k0 + eta) (sa + 2 * eta) (by linarith)
      (by linarith) (by linarith) (by linarith)
    refine ⟨P, Or.inl m, dom_triple nab ?_ ?_ ?_ ?_⟩
    · rw [e1, e2, e3]; linarith
    · rw [e1]; linarith
    · rw [e2]; linarith
    · rw [e3]; linarith
  by_cases pc : 0 < Bc
  · obtain ⟨eta, eta0, eta1, eta2⟩ := pos Bc pc
    obtain ⟨P, m, e1, e2, -, e4, -⟩ := mW (k0 + eta) (sa + 2 * eta) (by linarith)
      (by linarith) (by linarith) (by linarith)
    refine ⟨P, Or.inl m, dom_triple nac ?_ ?_ ?_ ?_⟩
    · rw [e1, e2, e4]; linarith
    · rw [e1]; linarith
    · rw [e2]; linarith
    · rw [e4]; linarith
  exfalso
  apply zK
  have eb : Bb = 0 := by linarith [not_lt.1 pb, not_lt.1 pc]
  have ec : Bc = 0 := by linarith [not_lt.1 pb, not_lt.1 pc]
  have ed : sd = 0 := by linarith
  refine Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, k0, sa, k00, by rw [← he]; linarith, sa0,
    by rw [← he]; linarith, by linarith, by linarith, by linarith, ?_, ?_⟩)))
  · rw [← he]; linarith
  · rw [← he]; linarith

/-! ## The set `Z` under the hypotheses of Lemma Z -/

/-- What Lemma Z [30] uses: `hab` the worst bad triple, `hcd` bad, the four mixed excesses at most
`Delta`, the sums forced by (H5), and the crossing condition (X). Symmetric in `a, b` and in `c, d`. -/
structure ZData (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  D : Ex v h {h, a, b} = 3 * (lv v h - fv v h)
  r0 : 0 < Ex v h {h, c, d}
  rD : Ex v h {h, c, d} ≤ Ex v h {h, a, b}
  acD : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  adD : Ex v h {h, a, d} ≤ Ex v h {h, a, b}
  bcD : Ex v h {h, b, c} ≤ Ex v h {h, a, b}
  bdD : Ex v h {h, b, d} ≤ Ex v h {h, a, b}
  sa : Ex v h {h, a, c} + Ex v h {h, a, d} ≤ 0
  sb : Ex v h {h, b, c} + Ex v h {h, b, d} ≤ 0
  sc : Ex v h {h, a, c} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} - Ex v h {h, c, d}
  sd : Ex v h {h, a, d} + Ex v h {h, b, d} ≤ Ex v h {h, a, b} - Ex v h {h, c, d}
  X1 : Ex v h {h, a, c} + Ex v h {h, b, d} ≤ Ex v h {h, a, b}
  X2 : Ex v h {h, a, d} + Ex v h {h, b, c} ≤ Ex v h {h, a, b}

theorem ex3 {h s t : Fin 5} (m : [h, s, t].Nodup) :
    Ex v h {h, s, t} = v {h, s, t} - v {h, s} - v {h, t} + lv v h := by
  unfold Ex; rw [X_triple h s t m]

/-- The numbers behind `ZData`. -/
structure ZN (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h
  Ecd : Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h
  Eac : Ex v h {h, a, c} = v {h, a, c} - v {h, a} - v {h, c} + lv v h
  Ead : Ex v h {h, a, d} = v {h, a, d} - v {h, a} - v {h, d} + lv v h
  Ebc : Ex v h {h, b, c} = v {h, b, c} - v {h, b} - v {h, c} + lv v h
  Ebd : Ex v h {h, b, d} = v {h, b, d} - v {h, b} - v {h, d} + lv v h
  f : 3 * fv v h = v {h, a} + v {h, b} + v {h, c} + v {h, d} - 1
  room : lv v h + Ex v h {h, c, d} ≤ 13 / 50
  g0 : 0 ≤ lv v h
  wa : 7 / 25 ≤ v {h, a}
  wb : 7 / 25 ≤ v {h, b}
  wc : 7 / 25 ≤ v {h, c}
  wd : 7 / 25 ≤ v {h, d}

theorem zn (H : Game v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) : ZN v h a b c d := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have w1 := w_bounds H ha
  have w2 := w_bounds H hb
  have w3 := w_bounds H hc
  have w4 := w_bounds H hd
  have t1 := t_bounds H ncd
  have g1 := lv_small H h
  have g0 : 0 ≤ lv v h := by
    have f := three_f (v := v) n
    have gf : fv v h ≤ lv v h := lv_nonneg_delta n
    linarith [w1.1, w2.1, w3.1, w4.1]
  refine ⟨ex3 (by simp [ha, hb, ab]), ex3 ncd, ex3 (by simp [ha, hc, ac]),
    ex3 (by simp [ha, hd, ad]), ex3 (by simp [hb, hc, bc]), ex3 (by simp [hb, hd, bd]),
    three_f n, ?_, g0, w1.1, w2.1, w3.1, w4.1⟩
  rw [ex3 ncd]; linarith [w3.1, w4.1, t1.2]

theorem ZData.swap_ab {h a b c d : Fin 5} (Z : ZData v h a b c d) : ZData v h b a c d := by
  have e : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  have n := Z.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  refine ⟨by simp [ha, hb, hc, hd, Ne.symm ab, ac, ad, bc, bd, cd], ?_, Z.r0, ?_, ?_, ?_, ?_, ?_,
    Z.sb, Z.sa, ?_, ?_, ?_, ?_⟩
  all_goals rw [e]
  exacts [Z.D, Z.rD, Z.bcD, Z.bdD, Z.acD, Z.adD, by linarith [Z.sc], by linarith [Z.sd],
    by linarith [Z.X2], by linarith [Z.X1]]

theorem ZData.swap_cd {h a b c d : Fin 5} (Z : ZData v h a b c d) : ZData v h a b d c := by
  have e : ({h, d, c} : Finset (Fin 5)) = {h, c, d} := by rw [Finset.pair_comm]
  have n := Z.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  refine ⟨by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, Ne.symm cd], Z.D, ?_, ?_, Z.adD, Z.acD,
    Z.bdD, Z.bcD, by linarith [Z.sa], by linarith [Z.sb], ?_, ?_, Z.X2, Z.X1⟩
  all_goals rw [e]
  exacts [Z.r0, Z.rD, Z.sd, Z.sc]

theorem ZK_swap_ab (h a b c d : Fin 5) : ZK v h b a c d = ZK v h a b c d := by
  have e : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  ext x
  simp only [ZK, Set.mem_ofPred_eq, e]
  constructor <;> rintro ⟨i, l, u, p1, p2, p3, p4, q, r1, r2, r3, r4⟩ <;>
    exact ⟨i, l, u, p2, p1, p3, p4, by linarith, r3, r4, r1, r2⟩

theorem ZK_swap_cd (h a b c d : Fin 5) : ZK v h a b d c = ZK v h a b c d := by
  have e : ({h, d, c} : Finset (Fin 5)) = {h, c, d} := by rw [Finset.pair_comm]
  ext x
  simp only [ZK, Set.mem_ofPred_eq, e]
  constructor <;> rintro ⟨i, l, u, p1, p2, p3, p4, q, r1, r2, r3, r4⟩ <;>
    exact ⟨i, l, u, p1, p2, p4, p3, q, r2, r1, r4, r3⟩

/-- A point of `Z` from `k = x_h - g`, `ra = rho_a`, `rc = rho_c`. -/
theorem mem_Z (H : Game v) {h a b c d : Fin 5} (Z : ZData v h a b c d) (k ra rc : ℝ)
    (k0 : 0 ≤ k) (kr : k ≤ Ex v h {h, c, d}) (ra0 : 0 ≤ ra)
    (raD : ra ≤ Ex v h {h, a, b} + k) (rc0 : 0 ≤ rc) (rck : rc ≤ 2 * k)
    (ac : Ex v h {h, a, c} + k ≤ ra + rc) (ad : Ex v h {h, a, d} + k ≤ ra + (2 * k - rc))
    (bc : Ex v h {h, b, c} + k ≤ Ex v h {h, a, b} + k - ra + rc)
    (bd : Ex v h {h, b, d} + k ≤ Ex v h {h, a, b} + k - ra + (2 * k - rc)) :
    ∃ x ∈ ZK v h a b c d, x h = lv v h + k ∧ x a = v {h, a} + ra - (lv v h + k) ∧
      x b = v {h, b} + (Ex v h {h, a, b} + k - ra) - (lv v h + k) ∧
      x c = v {h, c} + rc - (lv v h + k) ∧ x d = v {h, d} + (2 * k - rc) - (lv v h + k) := by
  have n := Z.nodup
  have N := zn H n
  have room := N.room
  have g0 := N.g0
  have D := Z.D
  have Eab := N.Eab
  have Eac := N.Eac
  have Ead := N.Ead
  have Ebc := N.Ebc
  have Ebd := N.Ebd
  have f := N.f
  have wa := N.wa
  have wb := N.wb
  have wc := N.wc
  have wd := N.wd
  obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n (lv v h + k) (v {h, a} + ra - (lv v h + k))
    (v {h, b} + (Ex v h {h, a, b} + k - ra) - (lv v h + k)) (v {h, c} + rc - (lv v h + k))
    (v {h, d} + (2 * k - rc) - (lv v h + k))
  refine ⟨_, ⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith) (by rw [e1]; linarith)
    (by rw [e2]; linarith) (by rw [e3]; linarith) (by rw [e4]; linarith) (by rw [e5]; linarith),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, e1, e2, e3, e4, e5⟩
  all_goals simp only [e1, e2, e3, e4, e5]
  all_goals linarith

/-- 30.1 (iii), the violated row `hac`. -/
theorem Z_mixed (H : Game v) {h a b c d : Fin 5} (Z : ZData v h a b c d) (z : Fin 5 → ℝ)
    (k0 : lv v h ≤ z h) (kr : z h < lv v h + Ex v h {h, c, d})
    (pc : v {h, c} ≤ z h + z c) (pa : v {h, a} ≤ z h + z a)
    (sab : (z h + z a - v {h, a}) + (z h + z b - v {h, b}) = Ex v h {h, a, b} + (z h - lv v h))
    (low : Ex v h {h, a, c} - (z h - lv v h) ≤ z h + z a - v {h, a})
    (vio : z h + z a + z c < v {h, a, c}) :
    ∃ x ∈ ZK v h a b c d, VNM.Dominates v x z := by
  have n := Z.nodup
  have N := zn H n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have acD := Z.acD
  have D := Z.D
  have rD := Z.rD
  have sa := Z.sa
  have sc := Z.sc
  have X1 := Z.X1
  have Eab := N.Eab
  have Eac := N.Eac
  obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ lv v h + Ex v h {h, c, d} - z h ∧
      m ≤ v {h, a, c} - z h - z a - z c :=
    ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨x, xm, e1, e2, e3, e4, e5⟩ := mem_Z H Z (z h - lv v h + m / 4)
    (z h + z a - v {h, a} + 2 * (m / 4))
    ((z h - lv v h + m / 4) + Ex v h {h, a, c} - (z h + z a - v {h, a} + 2 * (m / 4)))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨x, xm, dom_triple (p := h) (q := a) (r := c) (by simp [ha, hc, ac]) ?_ ?_ ?_ ?_⟩
  all_goals simp only [e1, e2, e4]
  all_goals linarith

/-- 30.1: all pairs `hj` held, `g <= z_h < g + E_cd` and `sig_i >= E_ij - k0` for the mixed
triples. Then a point of `Z` dominates `z`, or `z` is in `Z`. -/
theorem Z_upper (H : Game v) {h a b c d : Fin 5} (Z : ZData v h a b c d) (z : Fin 5 → ℝ)
    (hz : z ∈ VNM.imputations v) (zK : z ∉ ZK v h a b c d)
    (k0 : lv v h ≤ z h) (kr : z h < lv v h + Ex v h {h, c, d})
    (pa : v {h, a} ≤ z h + z a) (pb : v {h, b} ≤ z h + z b)
    (pc : v {h, c} ≤ z h + z c) (pd : v {h, d} ≤ z h + z d)
    (lac : Ex v h {h, a, c} - (z h - lv v h) ≤ z h + z a - v {h, a})
    (lad : Ex v h {h, a, d} - (z h - lv v h) ≤ z h + z a - v {h, a})
    (lbc : Ex v h {h, b, c} - (z h - lv v h) ≤ z h + z b - v {h, b})
    (lbd : Ex v h {h, b, d} - (z h - lv v h) ≤ z h + z b - v {h, b}) :
    ∃ x ∈ ZK v h a b c d, VNM.Dominates v x z := by
  have n := Z.nodup
  have N := zn H n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have D := Z.D
  have rD := Z.rD
  have r0 := Z.r0
  have acD := Z.acD
  have adD := Z.adD
  have bcD := Z.bcD
  have bdD := Z.bdD
  have sa := Z.sa
  have sb := Z.sb
  have sc := Z.sc
  have sd := Z.sd
  have X1 := Z.X1
  have X2 := Z.X2
  have Eab := N.Eab
  have Ecd := N.Ecd
  have f := N.f
  have s1 : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  rcases lt_trichotomy ((z h + z a - v {h, a}) + (z h + z b - v {h, b}))
    (Ex v h {h, a, b} + (z h - lv v h)) with lt | eq | gt
  · obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ lv v h + Ex v h {h, c, d} - z h ∧
        m ≤ Ex v h {h, a, b} + (z h - lv v h)
          - ((z h + z a - v {h, a}) + (z h + z b - v {h, b})) :=
      ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨k, hk⟩ : ∃ w, w = z h - lv v h + m / 4 := ⟨_, rfl⟩
    obtain ⟨ra, hra⟩ : ∃ w, w = z h + z a - v {h, a} + 2 * (m / 4) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ w, w = max 0 (max (k + Ex v h {h, a, c} - ra)
        (k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - ra))) := ⟨_, rfl⟩
    have s0 : 0 ≤ s := hs ▸ le_max_left _ _
    have s1' : k + Ex v h {h, a, c} - ra ≤ s := hs ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have s2' : k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - ra) ≤ s :=
      hs ▸ le_trans (le_max_right _ _) (le_max_right _ _)
    have U : ∀ u : ℝ, 0 ≤ u → k + Ex v h {h, a, c} - ra ≤ u →
        k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - ra) ≤ u → s ≤ u := fun u a1 a2 a3 =>
      hs ▸ max_le a1 (max_le a2 a3)
    have u1 : s ≤ 2 * k := U _ (by linarith) (by linarith) (by linarith)
    have u2 : s ≤ k + ra - Ex v h {h, a, d} := U _ (by linarith) (by linarith) (by linarith)
    have u3 : s ≤ k + (Ex v h {h, a, b} + k - ra) - Ex v h {h, b, d} :=
      U _ (by linarith) (by linarith) (by linarith)
    obtain ⟨x, xm, e1, e2, e3, -, -⟩ := mem_Z H Z k ra s
      (by linarith) (by linarith) (by linarith) (by linarith) s0 u1
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨x, xm, dom_triple (p := h) (q := a) (r := b) (by simp [ha, hb, ab]) ?_ ?_ ?_ ?_⟩
    all_goals simp only [e1, e2, e3]
    all_goals linarith
  · by_cases hac : v {h, a, c} ≤ z h + z a + z c
    swap
    · exact Z_mixed H Z z k0 kr pc pa eq lac (not_le.1 hac)
    have ecd : ({h, d, c} : Finset (Fin 5)) = {h, c, d} := by rw [Finset.pair_comm]
    have eab : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
    by_cases had : v {h, a, d} ≤ z h + z a + z d
    swap
    · obtain ⟨x, xm, xd⟩ := Z_mixed H Z.swap_cd z k0 (by rw [ecd]; exact kr) pd pa eq lad
        (not_le.1 had)
      exact ⟨x, ZK_swap_cd (v := v) h a b c d ▸ xm, xd⟩
    by_cases hbc : v {h, b, c} ≤ z h + z b + z c
    swap
    · obtain ⟨x, xm, xd⟩ := Z_mixed H Z.swap_ab z k0 kr pc pb (by rw [eab]; linarith) lbc
        (not_le.1 hbc)
      exact ⟨x, ZK_swap_ab (v := v) h a b c d ▸ xm, xd⟩
    by_cases hbd : v {h, b, d} ≤ z h + z b + z d
    swap
    · obtain ⟨x, xm, xd⟩ := Z_mixed H Z.swap_ab.swap_cd z k0 (by rw [ecd]; exact kr) pd pb
        (by rw [eab]; linarith) lbd (not_le.1 hbd)
      refine ⟨x, ?_, xd⟩
      rw [ZK_swap_cd, ZK_swap_ab] at xm
      exact xm
    exact absurd ⟨hz, k0, kr.le, pa, pb, pc, pd, by linarith, hac, had, hbc, hbd⟩ zK
  · obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ lv v h + Ex v h {h, c, d} - z h ∧
        m ≤ 2 * (z h - lv v h) - ((z h + z c - v {h, c}) + (z h + z d - v {h, d})) :=
      ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨e, he⟩ : ∃ w : ℝ, w = m / 8 := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ w, w = z h - lv v h + e := ⟨_, rfl⟩
    obtain ⟨tc, htc⟩ : ∃ w, w = z h + z c - v {h, c} + 2 * e := ⟨_, rfl⟩
    obtain ⟨td, htd⟩ : ∃ w, w = z h + z d - v {h, d} + 2 * e := ⟨_, rfl⟩
    obtain ⟨na, hna⟩ : ∃ w, w = max 0 (max (Ex v h {h, a, c} - k + td)
        (Ex v h {h, a, d} - k + tc)) := ⟨_, rfl⟩
    obtain ⟨nb, hnb⟩ : ∃ w, w = max 0 (max (Ex v h {h, b, c} - k + td)
        (Ex v h {h, b, d} - k + tc)) := ⟨_, rfl⟩
    have na0 : 0 ≤ na := hna ▸ le_max_left _ _
    have na1 : Ex v h {h, a, c} - k + td ≤ na :=
      hna ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have na2 : Ex v h {h, a, d} - k + tc ≤ na :=
      hna ▸ le_trans (le_max_right _ _) (le_max_right _ _)
    have nb0 : 0 ≤ nb := hnb ▸ le_max_left _ _
    have nb1 : Ex v h {h, b, c} - k + td ≤ nb :=
      hnb ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have nb2 : Ex v h {h, b, d} - k + tc ≤ nb :=
      hnb ▸ le_trans (le_max_right _ _) (le_max_right _ _)
    have sum : na + nb ≤ Ex v h {h, a, b} + k := by
      have ca : na = 0 ∨ na = Ex v h {h, a, c} - k + td ∨ na = Ex v h {h, a, d} - k + tc := by
        rw [hna]
        rcases max_choice (0:ℝ) (max (Ex v h {h, a, c} - k + td) (Ex v h {h, a, d} - k + tc))
          with q | q <;> rw [q]
        · exact Or.inl rfl
        rcases max_choice (Ex v h {h, a, c} - k + td) (Ex v h {h, a, d} - k + tc) with r | r
        exacts [Or.inr (Or.inl r), Or.inr (Or.inr r)]
      have cb : nb = 0 ∨ nb = Ex v h {h, b, c} - k + td ∨ nb = Ex v h {h, b, d} - k + tc := by
        rw [hnb]
        rcases max_choice (0:ℝ) (max (Ex v h {h, b, c} - k + td) (Ex v h {h, b, d} - k + tc))
          with q | q <;> rw [q]
        · exact Or.inl rfl
        rcases max_choice (Ex v h {h, b, c} - k + td) (Ex v h {h, b, d} - k + tc) with r | r
        exacts [Or.inr (Or.inl r), Or.inr (Or.inr r)]
      rcases ca with p | p | p <;> rcases cb with q | q | q <;> rw [p, q] <;> linarith
    obtain ⟨s, hs⟩ : ∃ w, w = max tc (max 0 (max (k + Ex v h {h, a, c} - na)
        (k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - na)))) := ⟨_, rfl⟩
    have s0 : tc ≤ s := hs ▸ le_max_left _ _
    have s0' : 0 ≤ s := hs ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have s1' : k + Ex v h {h, a, c} - na ≤ s :=
      hs ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have s2' : k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - na) ≤ s :=
      hs ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    have U : ∀ u : ℝ, tc ≤ u → 0 ≤ u → k + Ex v h {h, a, c} - na ≤ u →
        k + Ex v h {h, b, c} - (Ex v h {h, a, b} + k - na) ≤ u → s ≤ u := fun u a0 a1 a2 a3 =>
      hs ▸ max_le a0 (max_le a1 (max_le a2 a3))
    have tc0 : 0 ≤ tc := by linarith
    have td0 : 0 ≤ td := by linarith
    have u0 : s ≤ 2 * k - td := U _ (by linarith) (by linarith) (by linarith) (by linarith)
    have u2 : s ≤ k + na - Ex v h {h, a, d} :=
      U _ (by linarith) (by linarith) (by linarith) (by linarith)
    have u3 : s ≤ k + (Ex v h {h, a, b} + k - na) - Ex v h {h, b, d} :=
      U _ (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨x, xm, e1, -, -, e4, e5⟩ := mem_Z H Z k na s
      (by linarith) (by linarith) na0 (by linarith) s0' (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨x, xm, dom_triple (p := h) (q := c) (r := d) (by simp [hc, hd, cd]) ?_ ?_ ?_ ?_⟩
    all_goals simp only [e1, e4, e5]
    all_goals linarith

/-! ## Type M -/

/-- The bad triples at `h` are `hab` (the worst), `hac` and `hcd`. -/
structure TypeM (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bac : 0 < Ex v h {h, a, c}
  bcd : 0 < Ex v h {h, c, d}
  le : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  lecd : Ex v h {h, c, d} ≤ Ex v h {h, a, b}
  only : ∀ U ∈ tri h, 0 < Ex v h U → U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, c, d}

theorem TypeM.max {h a b c d : Fin 5} (T : TypeM v h a b c d) :
    ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b} := fun U hU => by
  by_cases q : 0 < Ex v h U
  · rcases T.only U hU q with rfl | rfl | rfl
    exacts [le_rfl, T.le, T.lecd]
  · exact le_trans (not_lt.1 q) (le_trans T.bac.le T.le)

theorem TypeM.two {h a b c d : Fin 5} (T : TypeM v h a b c d) : WorstTwo v h a b c d :=
  ⟨T.nodup, T.bac, T.le, T.max⟩

/-- A set of three partners-of-`h` triples that are told apart by their members. -/
theorem tri_ne_of_mem {h s t p q x : Fin 5} (m : x ∈ ({h, s, t} : Finset (Fin 5)))
    (nm : x ∉ ({h, p, q} : Finset (Fin 5))) : ({h, s, t} : Finset (Fin 5)) ≠ {h, p, q} :=
  fun e => nm (e ▸ m)

theorem univ_pair {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) :
    Finset.univ \ {h, a} = ({b, c, d} : Finset (Fin 5)) := by
  have key : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup →
      Finset.univ \ {h, a} = ({b, c, d} : Finset (Fin 5)) := by decide +kernel
  exact key h a b c d n

/-- Lemma Z applies to type M under (H5) at `ha` and `hc`. -/
theorem TypeM.zdata (H : Game v) {h a b c d : Fin 5} (T : TypeM v h a b c d)
    (h5a : Pn v h a ≤ v {h, a}) (h5c : Pn v h c ≤ v {h, c}) : ZData v h a b c d := by
  have n := T.nodup
  have N := zn H n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have D := worst_excess h _ (tri_mem h a b nab) T.max (lt_of_lt_of_le T.bac T.le)
  have good : ∀ s t : Fin 5, [h, s, t].Nodup → ({h, s, t} : Finset (Fin 5)) ≠ {h, a, b} →
      ({h, s, t} : Finset (Fin 5)) ≠ {h, a, c} → ({h, s, t} : Finset (Fin 5)) ≠ {h, c, d} →
      Ex v h {h, s, t} ≤ 0 := fun s t m n1 n2 n3 => by
    by_contra q
    rcases T.only _ (tri_mem h s t m) (not_le.1 q) with r | r | r
    exacts [n1 r, n2 r, n3 r]
  have gad : Ex v h {h, a, d} ≤ 0 := good a d (by simp [ha, hd, ad])
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]))
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm cd]))
    (tri_ne_of_mem (x := a) (by simp) (by simp [Ne.symm ha, ac, ad]))
  have gbc : Ex v h {h, b, c} ≤ 0 := good b c (by simp [hb, hc, bc])
    (tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]))
    (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]))
    (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]))
  have gbd : Ex v h {h, b, d} ≤ 0 := good b d (by simp [hb, hd, bd])
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]))
    (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]))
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
  have Sc := S c a b d (by
    simp [ha, hb, hc, hd, Ne.symm ac, Ne.symm bc, cd, ab, ad, bd]) h5c
  have e1 : v {h, c, a} = v {h, a, c} := by rw [Finset.pair_comm]
  have e2 : v {h, c, b} = v {h, b, c} := by rw [Finset.pair_comm]
  have f := N.f
  have Eab := N.Eab
  have Eac := N.Eac
  have Ead := N.Ead
  have Ebc := N.Ebc
  have Ecd := N.Ecd
  have bac := T.bac
  have le := T.le
  have lecd := T.lecd
  refine ⟨n, D, T.bcd, lecd, le, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

def MK (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  K2 v h a b c d ∪ ZK v h a b c d


/-- The four hypotheses of `gluing` for a player of type M. -/
theorem propsM (H : Game v) {h a b c d : Fin 5} (T : TypeM v h a b c d)
    (h1 : Arm v h (lv v h)) (h5a : Pn v h a ≤ v {h, a}) (h5c : Pn v h c ≤ v {h, c}) :
    Props v h (MK v h a b c d) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := T.zdata H h5a h5c
  have N := zn H n
  have D := Z.D
  have rD := Z.rD
  have r0 := Z.r0
  have sa := Z.sa
  have sc := Z.sc
  have X1 := Z.X1
  have bac := T.bac
  have le := T.le
  -- couples of bad triples other than `(hab, hac)`
  have pairsum : ∀ U U' : Finset (Fin 5), U ∈ tri h → U' ∈ tri h → U ≠ U' → 0 < Ex v h U →
      0 < Ex v h U' →
      Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + Ex v h {h, c, d} ∨
      (U = {h, a, b} ∧ U' = {h, a, c}) ∨ (U = {h, a, c} ∧ U' = {h, a, b}) := by
    intro U U' m m' ne p p'
    rcases T.only U m p with rfl | rfl | rfl <;> rcases T.only U' m' p' with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl ne
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | exact Or.inl (by linarith)
  have small : ∀ U U' : Finset (Fin 5), U ∈ tri h → U' ∈ tri h →
      ¬ (0 < Ex v h U ∧ 0 < Ex v h U') → Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} := by
    intro U U' m m' nb
    have a1 := T.max U m
    have a2 := T.max U' m'
    by_cases q : 0 < Ex v h U
    · have : Ex v h U' ≤ 0 := not_lt.1 fun q' => nb ⟨q, q'⟩
      linarith
    · linarith [not_lt.1 q]
  refine ⟨fun z hz zK _ nl => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, x1, x2⟩ := lowerM_L H T.two z hz (fun q => zK (Or.inl q)) nl
    exact ⟨x, x1.elim (fun q => Or.inl (Or.inl q)) Or.inr, x2⟩
  · -- (B1)
    intro j jh z hz zK _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have thr : (j = b ∨ j = c ∨ lv v h + Ex v h {h, a, c} ≤ z h) →
        lv v h + Ex v h {h, c, d} ≤ z h → Thr v h j (z h) := by
      intro cnd big
      refine ⟨lz, h1.mono L, fun U U' cU mU cU' mU' cp => ?_⟩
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
      have fin : Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) →
          X v h U + X v h U' + 3 * fv v h ≤ z h := fun q => by
        unfold Ex at q D
        linarith
      apply fin
      rcases pairsum U U' (mem U cU mU) (mem U' cU' mU') cp.1 bU bU' with q | q
      · linarith
      have notbc : j = b ∨ j = c → ¬ Couple h j {h, a, b} {h, a, c} := by
        rintro jj ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · have : a ∈ ({h, a, b} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
          have h2 : a ∈ ({h, a, c} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
          exact Finset.disjoint_left.1 c' this h2
        · rcases jj with rfl | rfl
          · simp [jh, Ne.symm ab, bc] at m2
          · simp [jh, Ne.symm ac, Ne.symm bc] at m1
        · rcases jj with rfl | rfl
          · exact m1 (by simp)
          · exact m2 (by simp)
      have symm : ∀ x y : Finset (Fin 5), Couple h j x y → Couple h j y x := by
        rintro x y ⟨ne, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · exact ⟨ne.symm, Or.inl c'.symm⟩
        · exact ⟨ne.symm, Or.inr (Or.inl ⟨m2, m1⟩)⟩
        · exact ⟨ne.symm, Or.inr (Or.inr ⟨m2, m1⟩)⟩
      have sumv : Ex v h U + Ex v h U' = Ex v h {h, a, b} + Ex v h {h, a, c} := by
        rcases q with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
        exact add_comm _ _
      have cab : Couple h j {h, a, b} {h, a, c} := by
        rcases q with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] at cp
        exacts [cp, symm _ _ cp]
      rcases cnd with r | r | r
      · exact absurd cab (notbc (Or.inl r))
      · exact absurd cab (notbc (Or.inr r))
      · linarith
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have m' : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    by_cases cA : (j = a ∨ j = d) ∧ z h < lv v h + Ex v h {h, a, c}
    · obtain ⟨jj, ze⟩ := cA
      obtain ⟨y, y1, y2⟩ := exists_between
        (lt_min ze (show z h < v {h, j} - z j by linarith))
      have y3 := y2.trans_le (min_le_left _ _)
      have y4 := y2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, e2, -, -, e5⟩ := memW H T.two (y - lv v h) 0 (by linarith)
        (by linarith) le_rfl (by linarith)
      have Pj : P j = v {h, j} - y := by
        rcases jj with rfl | rfl
        · rw [e2]; ring
        · rw [e5]; ring
      have zj0 := z0 j
      exact ⟨P, Or.inl (Or.inl m), dom_pair (p := h) (q := j) (Ne.symm jh)
        (by rw [e1, Pj]; linarith) (by rw [e1]; linarith) (by rw [Pj]; linarith)⟩
    have zr : z h < lv v h + Ex v h {h, c, d} := by
      by_contra q
      refine cA ⟨?_, not_le.1 fun q' => nt (thr (Or.inr (Or.inr q')) (not_lt.1 q))⟩
      rcases m' with r | r | r | r
      · exact Or.inl r
      · exact absurd (thr (Or.inl r) (not_lt.1 q)) nt
      · exact absurd (thr (Or.inr (Or.inl r)) (not_lt.1 q)) nt
      · exact Or.inr r
    obtain ⟨y, y1, y2⟩ := exists_between
      (lt_min zr (show z h < v {h, j} - z j by linarith))
    have y3 := y2.trans_le (min_le_left _ _)
    have y4 := y2.trans_le (min_le_right _ _)
    have zj0 := z0 j
    have bcd := T.bcd
    have gad : Ex v h {h, a, d} ≤ -Ex v h {h, a, c} := by linarith
    have gbc : Ex v h {h, b, c} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b c (by simp [hb, hc, bc])) q with r | r | r
      · exact tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]) r
    have gbd : Ex v h {h, b, d} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b d (by simp [hb, hd, bd])) q with r | r | r
      · exact tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]) r
    have fin : ∀ x ∈ ZK v h a b c d, x h = y → x j = v {h, j} - y →
        ∃ x ∈ MK v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
      intro x xm xh xj
      refine ⟨x, Or.inl (Or.inr xm), dom_pair (p := h) (q := j) (Ne.symm jh) ?_ ?_ ?_⟩
      all_goals linarith
    rcases m' with r | r | r | r
    · have big : lv v h + Ex v h {h, a, c} ≤ z h := not_lt.1 fun q => cA ⟨Or.inl r, q⟩
      obtain ⟨x, xm, e1, e2, -⟩ := mem_Z H Z (y - lv v h) 0 (y - lv v h + Ex v h {h, a, c})
        (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · obtain ⟨x, xm, e1, -, e3, -⟩ := mem_Z H Z (y - lv v h) (Ex v h {h, a, b} + (y - lv v h))
        (y - lv v h) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · obtain ⟨mx, hmx⟩ : ∃ w, w = max 0 (y - lv v h + Ex v h {h, b, c}) := ⟨_, rfl⟩
      have mx0 : 0 ≤ mx := hmx ▸ le_max_left _ _
      have mx1 : y - lv v h + Ex v h {h, b, c} ≤ mx := hmx ▸ le_max_right _ _
      have mx2 : mx ≤ Ex v h {h, a, b} - Ex v h {h, a, c} := by
        rw [hmx]; exact max_le (by linarith) (by linarith)
      have mx3 : mx ≤ y - lv v h := by rw [hmx]; exact max_le (by linarith) (by linarith)
      obtain ⟨x, xm, e1, -, -, e4, -⟩ := mem_Z H Z (y - lv v h)
        (Ex v h {h, a, b} + (y - lv v h) - mx) 0
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · have big : lv v h + Ex v h {h, a, c} ≤ z h := not_lt.1 fun q => cA ⟨Or.inr r, q⟩
      obtain ⟨x, xm, e1, -, -, -, e5⟩ := mem_Z H Z (y - lv v h) (y - lv v h) (2 * (y - lv v h))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have L := lv_le h _ (lz h)
    by_cases cW : z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c}
    · obtain ⟨x, x1, x2⟩ := wdom H T.two z hz (fun q => zK (Or.inl q)) P2 L cW
      exact ⟨x, x1.elim (fun q => Or.inl (Or.inl q)) Or.inr, x2⟩
    have big := not_lt.1 cW
    have zr : z h < lv v h + Ex v h {h, c, d} := by
      by_contra q
      have tm : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
        fun x y => tri_mem h x y
      -- every couple other than `(hab, hac)` is safe
      have two : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) + (z h - lv v h) ∨
          (0 < Ex v h U ∧ 0 < Ex v h U' ∧
            ((U = {h, a, b} ∧ U' = {h, a, c}) ∨ (U = {h, a, c} ∧ U' = {h, a, b}))) := by
        intro U m U' m' ne
        by_cases b' : 0 < Ex v h U ∧ 0 < Ex v h U'
        swap
        · exact Or.inl (by linarith [small U U' m m' b'])
        rcases pairsum U U' m m' ne b'.1 b'.2 with r | r
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨b'.1, b'.2, r⟩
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
        rcases two _ (tm j k m1) _ (tm x o m2) ne with r | ⟨-, -, r⟩
        · exact r
        have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, x, o} : Finset (Fin 5)) := by
          rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
        rcases am with ⟨r1 | r1, r2 | r2⟩
        · exact absurd (r1.symm.trans r2) jx
        · exact absurd (r1.symm.trans r2) jo
        · exact absurd (r1.symm.trans r2) kx
        · exact absurd (r1.symm.trans r2) ko
      apply ns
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
        rcases two _ (tm j k (by simp [hj, hk, jk])) _ (tm j o (by simp [hj, ho, jo])) ne with
          r | ⟨-, -, r⟩
        · linarith
        have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, j, o} : Finset (Fin 5)) := by
          rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;> simp
        have aj : a = j := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact r1
          · exact r1
          · exact r2
          · exact absurd (r1.symm.trans r2) ko
        have sumE : Ex v h {h, j, k} + Ex v h {h, j, o}
            = Ex v h {h, a, b} + Ex v h {h, a, c} := by
          rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
          exact add_comm _ _
        have sig : z h + z j - v {h, j} = z h + z a - v {h, a} := by rw [aj]
        linarith
      · exact disj j x k o (by simp [hj, hx, jx]) (by simp [hk, ho, ko]) jk jo (Ne.symm kx) xo
    have e0 : 0 ≤ z h - lv v h := by linarith
    have s0 : ∀ j, h ≠ j → 0 ≤ z h + z j - v {h, j} := fun j hj => by
      have := P2 h j hj; linarith
    have sa0 := s0 a ha
    have sb0 := s0 b hb
    have Ead : Ex v h {h, a, d} ≤ 0 := by linarith
    have Ebc : Ex v h {h, b, c} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b c (by simp [hb, hc, bc])) q with r | r | r
      · exact tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]) r
    have Ebd : Ex v h {h, b, d} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b d (by simp [hb, hd, bd])) q with r | r | r
      · exact tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]) r
    obtain ⟨x, xm, xd⟩ := Z_upper H Z z hz (fun q => zK (Or.inr q)) L zr (P2 h a ha) (P2 h b hb)
      (P2 h c hc) (P2 h d hd) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨x, Or.inl (Or.inr xm), xd⟩
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ q
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

/-! ## Own-piece stability, section [24] -/

/-- A point of the pieces of (hab, hac): upper with `x_d = w_d - x_h`, or lower with
`x_d = w_d - g`; and `x(hab) <= v(hab)`. -/
theorem K2_facts (H : Game v) {h a b c d : Fin 5} (T : WorstTwo v h a b c d) (u : Fin 5 → ℝ)
    (hu : u ∈ K2 v h a b c d) :
    ((lv v h ≤ u h ∧ u d = v {h, d} - u h) ∨ (u h ≤ lv v h ∧ u d = v {h, d} - lv v h)) ∧
    u h + u a + u b ≤ v {h, a, b} ∧ u h + u a + u b + u c + u d = 1 := by
  have n := T.nodup
  have N := numsM H T
  obtain ⟨c1, c2, c3, c4, c5, c6, K, Ks⟩ := chainM H T
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  have tot : ∀ x ∈ VNM.imputations v, x h + x a + x b + x c + x d = 1 := fun x hx => by
    rw [← sum5 x n, hx.1, H.univ]
  rcases hu with ((((⟨i, k, al, k0, ke, al0, ale, u1, u2, u3, u4, u5⟩ |
    ⟨i, u1, u2, u3, u4, u5, u6, u7⟩) | ⟨i, u1, u2, u3, u4, u5, u6⟩) |
    ⟨i, u1, u2, u3, u4, u5, u6⟩) | ⟨i, u1, u2, u3, u4, u5⟩)
  all_goals have s := tot u i
  · exact ⟨Or.inl ⟨by linarith, u2⟩, by linarith, s⟩
  · exact ⟨Or.inr ⟨u4, u1⟩, by linarith, s⟩
  · exact ⟨Or.inr ⟨u4, u1⟩, by linarith, s⟩
  · exact ⟨Or.inr ⟨by linarith, u1⟩, by linarith, s⟩
  · exact ⟨Or.inr ⟨by linarith, u1⟩, by linarith, s⟩

theorem ownM (H : Game v) {h a b c d : Fin 5} (T : TypeM v h a b c d) :
    OwnStable v h (MK v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have hx' : (x ∈ VNM.core v ∨ x ∈ ZK v h a b c d) ∨ x ∈ K2 v h a b c d := by
    rcases hx with q | q | q
    exacts [Or.inl (Or.inl q), Or.inr q, Or.inl (Or.inr q)]
  have Sc : ((S = {h, a, b} ∨ S = {h, a, c}) ∨ S = {h, c, d}) ∨
      (y h < lv v h ∧ ∃ j, j ≠ h ∧ S = {h, j}) := by
    rcases hS with bad | q
    · rw [bads, Finset.mem_filter] at bad
      rcases T.only S bad.1 bad.2 with r | r | r
      exacts [Or.inl (Or.inl (Or.inl r)), Or.inl (Or.inl (Or.inr r)), Or.inl (Or.inr r)]
    · exact Or.inr q
  have gh : y h < x h := by
    refine gt h ?_
    rcases Sc with ((r | r) | r) | ⟨-, j, -, r⟩ <;> rw [r] <;> simp
  have high : x ∈ VNM.core v ∨ x ∈ ZK v h a b c d →
      lv v h ≤ x h ∧ v {h, a, b} ≤ x h + x a + x b ∧ x h + x a + x b + x c + x d = 1 := by
    rintro (q | q)
    · refine ⟨core_level H q h, ?_, by rw [← sum5 x n, q.1.1, H.univ]⟩
      have := q.2 {h, a, b}
      rwa [sum3 x h a b nab] at this
    · exact ⟨q.2.1, q.2.2.2.2.2.2.2.1.ge, by rw [← sum5 x n, q.1.1, H.univ]⟩
  rcases hy with yK | yZ
  · rcases Sc with (old | rfl) | pair
    · exact ownW H T.two x y hx' yK S (Or.inl old) le gt
    swap
    · exact ownW H T.two x y hx' yK S (Or.inr pair) le gt
    rw [sum3 x h c d ncd] at le
    have g1 := gt c (by simp)
    have g2 := gt d (by simp)
    obtain ⟨ycase, yab, ys⟩ := K2_facts H T.two y yK
    rcases hx' with q | q
    · obtain ⟨-, xab, xs⟩ := high q
      linarith
    obtain ⟨xcase, -, -⟩ := K2_facts H T.two x q
    rcases xcase with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases ycase with ⟨y1, y2⟩ | ⟨y1, y2⟩ <;> linarith
  -- `y` in `Z`
  have yh : lv v h ≤ y h := yZ.2.1
  have yab : y h + y a + y b = v {h, a, b} := yZ.2.2.2.2.2.2.2.1
  have yac : v {h, a, c} ≤ y h + y a + y c := yZ.2.2.2.2.2.2.2.2.1
  have ys : y h + y a + y b + y c + y d = 1 := by rw [← sum5 y n, yZ.1.1, H.univ]
  have yd : v {h, d} ≤ y h + y d := yZ.2.2.2.2.2.2.1
  rcases Sc with ((rfl | rfl) | rfl) | ⟨yl, -⟩
  · rw [sum3 x h a b nab] at le
    have g1 := gt a (by simp)
    have g2 := gt b (by simp)
    linarith
  · rw [sum3 x h a c nac] at le
    have g1 := gt a (by simp)
    have g2 := gt c (by simp)
    linarith
  · rw [sum3 x h c d ncd] at le
    have g1 := gt c (by simp)
    have g2 := gt d (by simp)
    rcases hx' with q | q
    · obtain ⟨-, xab, xs⟩ := high q
      linarith
    obtain ⟨xcase, -, -⟩ := K2_facts H T.two x q
    rcases xcase with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
  · linarith

/-! ## Witness: a game with a player of type M

Pairs .3, triples .5 except `012`, `013` and `034` at .55, four-sets .7. Player 0 is of type M,
players 1 and 3 are two-bad, players 2 and 4 of type A. -/

def mn (S : Finset (Fin 5)) : ℕ :=
  if S.card = 2 then 30
  else if S.card = 3 then (if S = {0, 1, 2} ∨ S = {0, 1, 3} ∨ S = {0, 3, 4} then 55 else 50)
  else if S.card = 4 then 70 else if S.card = 5 then 100 else 0

noncomputable def mv (S : Finset (Fin 5)) : ℝ := mn S / 100

theorem mn_two : ∀ p q : Fin 5, p ≠ q → mn {p, q} = 30 := by decide

theorem mn_four : ∀ u : Fin 5, mn (Finset.univ.erase u) = 70 := by decide

theorem mn_three : ∀ U : Finset (Fin 5), U.card = 3 →
    mn U = 50 ∨ (mn U = 55 ∧ (U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 3, 4})) := by decide

theorem mregion : Game mv := by
  have val : ∀ (S : Finset (Fin 5)) (k : ℕ), mn S = k → mv S = k / 100 := by
    intro S k h; unfold mv; rw [h]
  refine ⟨?_, fun i => ?_, fun S c => ?_, fun S c => ?_, fun S c => ?_, ?_⟩
  · rw [val _ 100 (by decide)]; norm_num
  · rw [val _ 0 (by simp [mn])]; norm_num
  · rw [val _ 30 (by simp [mn, c])]; norm_num
  · rcases mn_three S c with q | q
    · rw [val _ 50 q]; norm_num
    · rw [val _ 55 q.1]; norm_num
  · rw [val _ 70 (by simp [mn, c])]; norm_num
  · rw [val _ 0 (by decide)]; norm_num

theorem witnessM : (∀ p q : Fin 5, p ≠ q → Pn mv p q ≤ mv {p, q}) ∧ TypeM mv 0 1 2 3 4 ∧
    ∃ Kh : Fin 5 → Set (Fin 5 → ℝ), Kh 0 = MK mv 0 1 2 3 4 ∧
    ∀ z ∈ VNM.imputations mv, z ∉ VNM.core mv ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core mv ∪ ⋃ h, Kh h, VNM.Dominates mv x z := by
  have val : ∀ (S : Finset (Fin 5)) (k : ℕ), mn S = k → mv S = k / 100 := by
    intro S k h; unfold mv; rw [h]
  have two : ∀ p q : Fin 5, p ≠ q → mv {p, q} = 30/100 := fun p q h => val _ 30 (mn_two p q h)
  have X0 : ∀ h : Fin 5, ∀ U ∈ tri h, Ex mv h U = mv U - 60/100 + lv mv h := by
    intro h U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  have up : ∀ h : Fin 5, lv mv h ≤ 3/40 := by
    intro h
    refine lv_le h _ ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le := (mregion.three _ c).2
      rw [two h x hx.symm, two h y hy.symm]; linarith
  have lo : ∀ h : Fin 5, 0 ≤ lv mv h := fun h => by
    refine le_trans ?_ (le_max_left _ _)
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  have h1 : ∀ h : Fin 5, Arm mv h (lv mv h) := fun h u hu => by
    rw [two h u hu.symm, val _ 70 (mn_four u)]
    have := lo h
    norm_num
    linarith
  have sp : ∀ h j k x y : Fin 5, [h, j, k, x, y].Nodup → mn {h, j, k} = 55 →
      lv mv h = 3/40 := by
    intro h j k x y n s
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨-, -, hx, hy⟩, -⟩ := n0
    have a := arm_le_lv (v := mv) n
    rw [two h x hx, two h y hy, val _ 55 s] at a
    refine le_antisymm (up h) (le_trans (by norm_num) a)
  have badj : ∀ h : Fin 5, ∀ U ∈ tri h, 0 < Ex mv h U →
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 3, 4} := by
    intro h U hU b
    rw [X0 h U hU] at b
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    rcases mn_three U hU.1.2 with q | q
    · rw [val U 50 q] at b
      have := up h
      norm_num at b
      linarith
    · exact q.2
  have isbad : ∀ h : Fin 5, ∀ U ∈ tri h, mn U = 55 → lv mv h = 3/40 → Ex mv h U = 1/40 := by
    intro h U hU s l
    rw [X0 h U hU, val U 55 s, l]; norm_num
  have l0 := sp 0 1 2 3 4 (by decide) (by decide)
  have l1 := sp 1 0 2 3 4 (by decide) (by decide)
  have l2 := sp 2 0 1 3 4 (by decide) (by decide)
  have l3 := sp 3 0 1 4 2 (by decide) (by decide)
  have l4 := sp 4 0 3 1 2 (by decide) (by decide)
  have T0 : TypeM mv 0 1 2 3 4 := by
    have e1 := isbad 0 {0, 1, 2} (by decide) (by decide) l0
    have e2 := isbad 0 {0, 1, 3} (by decide) (by decide) l0
    have e3 := isbad 0 {0, 3, 4} (by decide) (by decide) l0
    exact ⟨by decide, by rw [e2]; norm_num, by rw [e3]; norm_num, by rw [e1, e2], by rw [e1, e3],
      fun U hU b => badj 0 U hU b⟩
  have B : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup → ({h, a, b} : Finset (Fin 5)) ∈ tri h →
      ({h, a, c} : Finset (Fin 5)) ∈ tri h → mn {h, a, b} = 55 → mn {h, a, c} = 55 →
      lv mv h = 3/40 → (∀ U ∈ tri h, U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 3, 4} →
        U = {h, a, b} ∨ U = {h, a, c}) → TwoBad mv h a b c d := by
    intro h a b c d n m1 m2 s1 s2 l only
    have e1 := isbad h _ m1 s1 l
    have e2 := isbad h _ m2 s2 l
    exact ⟨n, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e1, e2],
      fun U hU q => only U hU (badj h U hU q)⟩
  have A : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup → ({h, a, b} : Finset (Fin 5)) ∈ tri h →
      mn {h, a, b} = 55 → lv mv h = 3/40 →
      (∀ U ∈ tri h, U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 3, 4} → U = {h, a, b}) →
      TypeA mv h a b c d := by
    intro h a b c d n m s l only
    have e := isbad h _ m s l
    exact ⟨n, by rw [e]; norm_num, fun U hU q => only U hU (badj h U hU q)⟩
  have T1 : TwoBad mv 1 0 2 3 4 :=
    B 1 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) l1 (by decide)
  have T3 : TwoBad mv 3 0 1 4 2 :=
    B 3 0 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) l3 (by decide)
  have A2 : TypeA mv 2 0 1 3 4 := A 2 0 1 3 4 (by decide) (by decide) (by decide) l2 (by decide)
  have A4 : TypeA mv 4 0 3 1 2 := A 4 0 3 1 2 (by decide) (by decide) (by decide) l4 (by decide)
  have h5 : ∀ p q : Fin 5, p ≠ q → Pn mv p q ≤ mv {p, q} := by
    have key : ∀ p q : Fin 5, p ≠ q → ∑ j ∈ Finset.univ \ {p, q}, mn {p, q, j} ≤ 160 := by decide
    intro p q pq
    have k : ((∑ j ∈ Finset.univ \ {p, q}, mn {p, q, j} : ℕ) : ℝ) ≤ 160 := by
      exact_mod_cast key p q pq
    rw [Nat.cast_sum] at k
    unfold Pn mv
    rw [← Finset.sum_div, ← mv, two p q pq]
    linarith
  refine ⟨h5, T0, ![MK mv 0 1 2 3 4, K2 mv 1 0 2 3 4, ArmA mv 2 0 1 3 4, K2 mv 3 0 1 4 2,
    ArmA mv 4 0 3 1 2], rfl, external_of_props mregion h5 _ fun h => ?_⟩
  fin_cases h
  · exact propsM mregion T0 (h1 0) (h5 0 1 (by decide)) (h5 0 3 (by decide))
  · exact propsTwo mregion T1 (h1 1)
  · exact propsA mregion A2 (h1 2)
  · exact propsTwo mregion T3 (h1 3)
  · exact propsA mregion A4 (h1 4)

#print axioms propsM
#print axioms ownM
#print axioms witnessM

end VNM.Tops
