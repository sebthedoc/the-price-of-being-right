import CutTwo
import TypeM5
import H5Ext

/-!
[J.5] and [J.6] for an M player under the cut.
-/

set_option maxHeartbeats 4000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

theorem lowerM_Low (H : Game v) {h a b c d : Fin 5} (T : WorstTwo v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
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
      ∃ P ∈ Low v h a b c d, P h = x ∧ P a = xa ∧ P b = t - g - xa ∧ P c = r - x ∧
        P d = s - g := by
    intro x xa x1 x2 a1 a2 a3
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n x xa (t - g - xa) (r - x) (s - g)
    refine ⟨_, Or.inl (Or.inl (Or.inl (⟨mk _ (by rw [e1, e2, e3, e4, e5]; linarith)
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
      ∃ P ∈ Low v h a b c d, P h = x ∧ P a = lm - 2 * xc ∧ P b = t - u + g - x + xc ∧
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
      ∃ P ∈ Low v h a b c d, P h = x ∧ P a = xa ∧ P b = t - g + (m1 - x) / 2 - xa ∧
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
      ∃ P ∈ Low v h a b c d, P h = x ∧ P a = p - ms ∧ P b = q - ms ∧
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
  have viaKa : ∀ P ∈ Low v h a b c d, z h < P h → z a < P a → P h + P a ≤ p →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair ha (by rw [← hp]; exact x3) x1 x2⟩
  have viaKb : ∀ P ∈ Low v h a b c d, z h < P h → z b < P b → P h + P b ≤ q →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair hb (by rw [← hq]; exact x3) x1 x2⟩
  have viaKc : ∀ P ∈ Low v h a b c d, z h < P h → z c < P c → P h + P c ≤ r →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair hc (by rw [← hr]; exact x3) x1 x2⟩
  have viaKd : ∀ P ∈ Low v h a b c d, z h < P h → z d < P d → P h + P d ≤ s →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair hd (by rw [← hs]; exact x3) x1 x2⟩
  have viaAB : ∀ P ∈ Low v h a b c d, z h < P h → z a < P a → z b < P b → P h + P a + P b ≤ t →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 x4 =>
    ⟨P, Or.inl m, dom_triple nab (by rw [← ht]; exact x4) x1 x2 x3⟩
  have viaAC : ∀ P ∈ Low v h a b c d, z h < P h → z a < P a → z c < P c → P h + P a + P c ≤ u →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 x4 =>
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
      exact Or.inl (Or.inl (Or.inl (⟨hz, by rw [← hs, ← hg]; exact ed,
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

/-- The pair at the fifth player of an M player, above the couple with `hcd`. -/
theorem lemmaPm (H : Game v) {h a b c d : Fin 5} (T : TypeM v h a b c d)
    (z : Fin 5 → ℝ) (h1 : Arm v h (z h)) (lz : Lev v h (z h))
    (zr : lv v h + Ex v h {h, c, d} ≤ z h) (hd : Thr v d h (z d))
    (hlt : z h + z d < v {h, d}) (hP : Pn v h d ≤ v {h, d}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd'⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := numsM H T.two
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbc : [h, b, c].Nodup := by simp [hb, hc, bc]
  have L := lv_le h _ lz
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  have d0 : fv v h ≤ lv v h := le_max_left _ _
  have f := three_f (v := v) n
  have x1 := X_triple (v := v) h a b nab
  have x2 := X_triple (v := v) h a c nac
  have x3 := X_triple (v := v) h b c nbc
  have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
    have := N.g2
    unfold Ex; rw [x1]; linarith
  refine lemmaPj H z (p := h) (w := d) (q := a) (b := b) (c := c)
    (by simp [ha, hb, hc, hd', ab, ac, bc, Ne.symm ad, Ne.symm bd, Ne.symm cd])
    lz h1 (fun U U' cU mU cU' mU' cp ne => ?_) ?_ hd hlt hP
  · by_cases bU : 0 < Ex v h U
    swap
    · exact Or.inl (lev_of_good (not_lt.1 bU))
    by_cases bU' : 0 < Ex v h U'
    swap
    · exact Or.inr (Or.inl (lev_of_good (not_lt.1 bU')))
    refine Or.inr (Or.inr ?_)
    have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
    rw [S]
    have le := T.le
    have lecd := T.lecd
    have sum : Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + Ex v h {h, c, d} := by
      rcases T.only U (mem U cU mU) bU with rfl | rfl | rfl <;>
        rcases T.only U' (mem U' cU' mU') bU' with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl cp.1
        | exact absurd (Or.inl ⟨rfl, rfl⟩) ne
        | exact absurd (Or.inr ⟨rfl, rfl⟩) ne
        | linarith
    unfold Ex at sum Eab zr
    linarith
  · have eac : Ex v h {h, a, c} ≤ Ex v h {h, a, b} := T.le
    have ebc : Ex v h {h, b, c} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b c nbc) q with r | r | r
      · exact tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]) r
    unfold Ex at Eab eac ebc
    linarith

/-- **A cut M player.**  As `two_cut`, with the `Z` points of type M (`ZK`) and H1. -/
theorem m_cut (H : Game v) {h a b c d : Fin 5} (T : TypeM v h a b c d)
    (h1 : Arm v h (lv v h)) (h5a : Pn v h a ≤ v {h, a}) (h5c : Pn v h c ≤ v {h, c})
    (J : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2)
    (K : Set (Fin 5 → ℝ)) (s1 : ∀ x, TB v h a b c d x → x ∈ K)
    (pa : PaP v h a b c d K) (srv : SrvP v h a b c d K) (s3 : Low v h a b c d ⊆ K)
    (s4 : ZK v h a b c d ⊆ K) :
    PropsT v h K (fun j t => Thr v h j t ∨ (j = d ∧ lv v h + Ex v h {h, c, d} ≤ t)) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have na : [a, h, b, c, d].Nodup := by
    simp [Ne.symm ha, ab, ac, ad, hb, hc, hd, bc, bd, cd]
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
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have g2 := (numsM H T.two).g2
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  have Lh : Lc v h a b c d = lv v h + e := by
    have Eac : e = lv v h + (v {h, a, c} - v {h, a} - v {h, c}) := by
      rw [he]; unfold Ex; rw [X_triple h a c nac]; ring
    unfold Lc
    linarith
  have c1 : ∀ x : Fin 5, ({a, h, x} : Finset (Fin 5)) = {h, a, x} := fun x =>
    Finset.insert_comm a h {x}
  have qp : ({a, h} : Finset (Fin 5)) = {h, a} := Finset.pair_comm a h
  have La : Lc v a h b c d = lv v h + e - v {h, d} + v {a, d} := by
    rw [← Lh]
    unfold Lc
    rw [c1, c1, qp]
    ring
  have J' : v {h, a} < Lc v h a b c d + Lc v a h b c d := by
    unfold Lc
    rw [c1, c1, qp]
    linarith
  have hh : v {h, a} + v {h, d} - v {a, d} ≤ 2 * Lc v h a b c d := by
    unfold Lc
    linarith
  have sub : ∀ z : Fin 5 → ℝ, (∃ x ∈ K, VNM.Dominates v x z) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
  refine ⟨fun z hz zK _ nl => ?_, fun j jh z hz zK _ zj lz lj nt => ?_,
    fun S Sc hS z hz zK _ P2 lz _ ns => ?_, ?_⟩
  · obtain ⟨x, hx, dm⟩ := lowerM_Low H T.two z hz (fun a' => zK (s3 a')) nl
    exact ⟨x, hx.elim (fun m => Or.inl (s3 m)) Or.inr, dm⟩
  · -- (B1)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have nt1 : ¬ Thr v h j (z h) := fun a' => nt (Or.inl a')
    by_cases jd : j = d
    · -- the pair at the fifth player, below the couple with `hcd`: a point of `Z`
      have zr : z h < lv v h + Ex v h {h, c, d} := not_le.1 fun q => nt (Or.inr ⟨jd, q⟩)
      rw [jd] at zj
      obtain ⟨y, y1, y2⟩ := exists_between
        (lt_min zr (show z h < v {h, d} - z d by linarith))
      have y3 := y2.trans_le (min_le_left _ _)
      have y4 := y2.trans_le (min_le_right _ _)
      have sd := Z.sd
      have X2 := Z.X2
      have bdD := Z.bdD
      have scc := Z.sc
      have sbb := Z.sb
      have bcD := Z.bcD
      have eab0 : 0 ≤ Ex v h {h, a, b} := by linarith
      obtain ⟨k, hk⟩ : ∃ k, k = y - lv v h := ⟨_, rfl⟩
      have k0 : 0 ≤ k := by linarith
      have kr : k ≤ Ex v h {h, c, d} := by linarith
      obtain ⟨ra, hra⟩ : ∃ w, w = max (Ex v h {h, a, c} - k)
          (max 0 (Ex v h {h, a, d} + k)) := ⟨_, rfl⟩
      have r1 : Ex v h {h, a, c} - k ≤ ra := hra ▸ le_max_left _ _
      have r2 : 0 ≤ ra := hra ▸ le_trans (le_max_left _ _) (le_max_right _ _)
      have r3 : Ex v h {h, a, d} + k ≤ ra := hra ▸ le_trans (le_max_right _ _) (le_max_right _ _)
      have r4 : ra ≤ Ex v h {h, a, b} + k := by
        rw [hra]; exact max_le (by linarith) (max_le (by linarith) (by linarith))
      have r5 : ra ≤ Ex v h {h, a, b} - Ex v h {h, b, d} := by
        rw [hra]; exact max_le (by linarith) (max_le (by linarith) (by linarith))
      have r6 : ra ≤ Ex v h {h, a, b} - Ex v h {h, b, c} + 2 * k := by
        rw [hra]; exact max_le (by linarith) (max_le (by linarith) (by linarith))
      obtain ⟨x, xm, e1, -, -, -, e5⟩ := mem_Z H Z k ra (2 * k) k0 kr r2 r4 (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      have xh : x h = y := by rw [e1, hk]; ring
      have xd : x d = v {h, d} - y := by rw [e5, hk]; ring
      exact ⟨x, Or.inl (s4 xm), dom_pair hd (by rw [xh, xd]; linarith) (by rw [xh]; exact y1)
        (by rw [xd]; linarith)⟩
    by_cases hja : j = a ∧ z h < lv v h + e
    · obtain ⟨rj, ze⟩ := hja
      rw [rj] at zj lj
      have La' := lv_le a _ lj
      have use_h : ∀ y : ℝ, z h < y → y < v {h, a} - z a → y ≤ Lc v h a b c d →
          2 * y ≤ v {h, a} + v {h, d} - v {a, d} →
          ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
        intro y y1 y2 y3 y4
        obtain ⟨x, t, e1, e2⟩ := tb_pt H n y (by linarith) y3 y4
        exact ⟨x, Or.inl (s1 x t), dom_pair ha (by rw [e1, e2]; linarith) (by rw [e1]; linarith)
          (by rw [e2]; linarith)⟩
      have use_a : ∀ y : ℝ, z a < y → y < v {h, a} - z h → y ≤ Lc v a h b c d →
          2 * y ≤ v {h, a} + v {a, d} - v {h, d} →
          ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
        intro y y1 y2 y3 y4
        obtain ⟨x, m, e1, e2⟩ := pa y (by linarith) y3 y4 (by linarith)
        exact ⟨x, Or.inl m, dom_pair (Ne.symm ha) (by rw [qp, e1, e2]; linarith)
          (by rw [e1]; linarith) (by rw [e2]; linarith)⟩
      rw [← Lh] at ze
      by_cases zq : z a < Lc v a h b c d
      · obtain ⟨y, y1, y2⟩ := exists_between
          (show max (z h) (v {h, a} - Lc v a h b c d) <
              min (v {h, a} - z a) (Lc v h a b c d) from
            max_lt (lt_min (by linarith) ze) (lt_min (by linarith) (by linarith)))
        have b1 := (le_max_left _ _).trans_lt y1
        have b2 := (le_max_right _ _).trans_lt y1
        have a1 := y2.trans_le (min_le_left _ _)
        have a2 := y2.trans_le (min_le_right _ _)
        by_cases cc : 2 * y ≤ v {h, a} + v {h, d} - v {a, d}
        · exact use_h y b1 a1 a2.le cc
        · exact use_a (v {h, a} - y) (by linarith) (by linarith) (by linarith) (by linarith)
      · have zq' := not_lt.1 zq
        obtain ⟨y, y1, y2⟩ := exists_between (show z h < v {h, a} - z a by linarith)
        have : 2 * (v {h, a} - Lc v a h b c d) ≤ v {h, a} + v {h, d} - v {a, d} := by
          unfold Lc
          rw [c1, c1, qp]
          linarith
        exact use_h y y1 y2 (by linarith) (by linarith)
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
    have cA : ¬ ((j = a ∨ j = d) ∧ z h < lv v h + Ex v h {h, a, c}) := by
      rintro ⟨r | r, q⟩
      · exact hja ⟨r, by rw [he]; exact q⟩
      · exact jd r
    have zr : z h < lv v h + Ex v h {h, c, d} := by
      by_contra q
      refine cA ⟨?_, not_le.1 fun q' => nt1 (thr (Or.inr (Or.inr q')) (not_lt.1 q))⟩
      rcases m' with r | r | r | r
      · exact Or.inl r
      · exact absurd (thr (Or.inl r) (not_lt.1 q)) nt1
      · exact absurd (thr (Or.inr (Or.inl r)) (not_lt.1 q)) nt1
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
        ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro x xm xh xj
      refine ⟨x, Or.inl (s4 xm), dom_pair (p := h) (q := j) (Ne.symm jh) ?_ ?_ ?_⟩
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
    have L := lv_le h _ (lz h)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    by_cases cW : z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c}
    · rw [← he] at cW
      have sig := P2 h a ha
      by_cases side : v {a, d} - z a ≤ v {h, d} - z h
      · exact sub z (joint_case H n z hz P2 L (by rw [Lh]; linarith) side K s1 zK)
      · have side' := (not_le.1 side).le
        refine sub z (srv z hz P2 (lv_le a _ (lz a)) ?_ (not_le.1 side) zK)
        rw [La, qp]
        linarith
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
    obtain ⟨x, xm, xd⟩ := Z_upper H Z z hz (fun q => zK (s4 q)) L zr (P2 h a ha) (P2 h b hb)
      (P2 h c hc) (P2 h d hd) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨x, Or.inl (s4 xm), xd⟩
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ q
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

/-- **A cut M player inside the assembly.** -/
theorem m_cut_K (H : Game v) {h a b c d : Fin 5} (T : TypeM v h a b c d)
    (h5a : Pn v h a ≤ v {h, a}) (h5c : Pn v h c ≤ v {h, c})
    (J : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2)
    (Kc : Fin 5 → Set (Fin 5 → ℝ))
    (Ch : Kc h = (PW v h a b c d ∩ Cut v h) ∪ PS v h a b c d ∪ PZ v h a b c d ∪
      PM v h a b c d ∪ PL v h a b c d ∪ ZK v h a b c d)
    (Pa : PaP v h a b c d (VNM.core v ∪ ⋃ h, Kc h))
    (Sr : SrvP v h a b c d (VNM.core v ∪ ⋃ h, Kc h)) :
    PropsT v h (VNM.core v ∪ ⋃ h, Kc h) (fun j t => Thr v h j t ∨ (j = d ∧ lv v h + Ex v h {h, c, d} ≤ t)) := by
  have kh : ∀ x ∈ Kc h, x ∈ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
    Or.inr (Set.mem_iUnion.2 ⟨h, hx⟩)
  obtain ⟨ab, -, -, -, cd, -, -⟩ := names5 T.nodup
  have b := lt_of_lt_of_le T.bac T.le
  have h1 : Arm v h (lv v h) := arm_of_four T.nodup (arm_of_bad H ab b) (arm_of_bad' H ab b)
    (arm_of_bad H cd T.bcd) (arm_of_bad' H cd T.bcd)
  have g2 := (numsM H T.two).g2
  refine m_cut H T h1 h5a h5c J _ (fun x t => kh x ?_) Pa Sr
    (fun x hx => kh x ?_) (fun x hx => kh x ?_)
  · rw [Ch]
    exact .inl (.inl (.inl (.inl (.inl (tb_mem H T.nodup (by linarith) (fun i j C => cut_m H T C) t)))))
  · rw [Ch]
    rcases hx with ((hx | hx) | hx) | hx
    exacts [.inl (.inl (.inl (.inl (.inr hx)))), .inl (.inl (.inl (.inr hx))),
      .inl (.inl (.inr hx)), .inl (.inr hx)]
  · rw [Ch]
    exact .inr hx

#print axioms lowerM_Low
#print axioms m_cut
#print axioms lemmaPm
#print axioms m_cut_K

end VNM.Tops
