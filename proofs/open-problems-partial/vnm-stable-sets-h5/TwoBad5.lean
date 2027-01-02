import TypeA5

/-!
# Two-bad players (THEOREM-H5-frozen-v4, sections [13], [16] and [24]), without joint cut

`h` is the player (`k` in [16]), `a` the shared partner, `d` outside both bad triples `hab`, `hac`,
with `E_ac <= E_ab`.  H1 is assumed as in [9].
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- Lemma R in the direction needed: `h` is safe at `S` for `z` if the three kinds of rows hold
in excess form. -/
theorem safe_of_excess {h : Fin 5} (h1 : Arm v h (lv v h)) (z : Fin 5 → ℝ)
    (l : Lev v h (z h)) (S : Finset (Fin 5)) (Sc : S.card = 3) (hS : h ∈ S)
    (e1 : ∀ j k a o : Fin 5, [h, j, k, a, o].Nodup → S = {h, j, k} →
      Ex v h {h, j, k} + Ex v h {h, a, o} ≤ 3 * (lv v h - fv v h) + (z h - lv v h))
    (e2 : ∀ j k a o : Fin 5, [h, j, k, a, o].Nodup → S = {h, j, k} →
      Ex v h {h, j, k} + Ex v h {h, j, o} ≤
        3 * (lv v h - fv v h) + (z h - lv v h) + (z h + z j - v {h, j}))
    (e3 : ∀ j k a o : Fin 5, [h, j, k, a, o].Nodup → S = {h, j, k} →
      Ex v h {h, j, a} + Ex v h {h, k, o} ≤ 3 * (lv v h - fv v h) + (z h - lv v h)) :
    Safe v h S z := by
  refine ⟨l, fun a o ha ho ao => ?_⟩
  obtain ⟨j, k, jk, e⟩ := Finset.card_eq_two.1
    (show (S.erase h).card = 2 by rw [Finset.card_erase_of_mem hS, Sc])
  have Se : S = {h, j, k} := by rw [← e, Finset.insert_erase hS]
  have mj : j ∈ S.erase h := by rw [e]; simp
  have mk : k ∈ S.erase h := by rw [e]; simp
  have hj : h ≠ j := (Ne.symm (Finset.ne_of_mem_erase mj))
  have hk : h ≠ k := (Ne.symm (Finset.ne_of_mem_erase mk))
  have aS := ha; have oS := ho
  rw [Se] at aS oS
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at aS oS
  obtain ⟨ah, aj, ak⟩ := aS
  obtain ⟨oh, oj, ok⟩ := oS
  have rows : ∀ p q : Fin 5, [h, p, q, a, o].Nodup → S = {h, p, q} →
      v {h, a, o} + v {h, p, q} - 1 ≤ z h ∧
      v {h, a} + v {h, p, o} - z h - (z h + z p) ≤ 1 - v {h, p, q} ∧
      v {h, p, a} + v {h, q, o} ≤ 1 + z h := by
    intro p q n Sp
    have r1 := e1 p q a o n Sp
    have r2 := e2 p q a o n Sp
    have r3 := e3 p q a o n Sp
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨hp, hq, ha', ho'⟩, ⟨pq, pa, po⟩, ⟨qa, qo⟩, ao'⟩ := n0
    have f : 3 * fv v h = v {h, p} + v {h, q} + v {h, a} + v {h, o} - 1 := three_f n
    unfold Ex at r1 r2 r3
    rw [X_triple h p q (by simp [hp, hq, pq]), X_triple h a o (by simp [ha', ho', ao'])] at r1
    rw [X_triple h p q (by simp [hp, hq, pq]), X_triple h p o (by simp [hp, ho', po])] at r2
    rw [X_triple h p a (by simp [hp, ha', pa]), X_triple h q o (by simp [hq, ho', qo])] at r3
    exact ⟨by linarith, by linarith, by linarith⟩
  have n1 : [h, j, k, a, o].Nodup := by
    simp [hj, hk, Ne.symm ah, Ne.symm oh, jk, Ne.symm aj, Ne.symm oj, Ne.symm ak, Ne.symm ok, ao]
  have n2 : [h, k, j, a, o].Nodup := by
    simp [hj, hk, Ne.symm ah, Ne.symm oh, Ne.symm jk, Ne.symm aj, Ne.symm oj, Ne.symm ak,
      Ne.symm ok, ao]
  have Skj : v {h, k, j} = v {h, j, k} := by rw [Finset.pair_comm]
  have R1 := rows j k n1 Se
  have R2 := rows k j n2 (by rw [Se, Finset.pair_comm])
  have Sjk : v S = v {h, j, k} := by rw [Se]
  have A1 : v {h, a} - (1 - v (Finset.univ.erase a)) ≤ z h := (h1 a ah).trans (lv_le h _ l)
  have mem : ∀ p ∈ S, p ≠ h → p = j ∨ p = k := by
    intro p hp ph
    rw [Se] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    exact hp.resolve_left ph
  refine ⟨by rw [Sjk]; exact R1.1, A1, fun p hp ph => ?_, fun p hp q hq ph qh pq => ?_⟩
  · rcases mem p hp ph with rfl | rfl
    · rw [Sjk]; exact R1.2.1
    · have := R2.2.1
      rw [Skj] at this
      rw [Sjk]; exact this
  · rcases mem p hp ph with rfl | rfl <;> rcases mem q hq qh with rfl | rfl
    · exact absurd rfl pq
    · exact R1.2.2
    · exact R2.2.2
    · exact absurd rfl pq

/-- The data of a two-bad player. -/
structure TwoBad (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bab : 0 < Ex v h {h, a, b}
  bac : 0 < Ex v h {h, a, c}
  le : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  only : ∀ U ∈ tri h, 0 < Ex v h U → U = {h, a, b} ∨ U = {h, a, c}

/-- The numbers of [16]: `g`, the two excesses `Delta`, `e`, and the region inequalities. -/
structure Nums (g f p q r s t u De e : ℝ) : Prop where
  g2 : 2 * g = r + s + t - 1
  f3 : 3 * f = p + q + r + s - 1
  dD : De = 3 * (g - f)
  De_t : p + q - t = g - De
  De_u : p + r - u = g - e
  e0 : 0 < e
  eD : e ≤ De
  s2 : 1/100 ≤ p + q - t
  gp : g ≤ p
  gq : g ≤ q
  gr : g ≤ r
  gs : g ≤ s
  g1 : g ≤ 1/8
  H3 : t + u ≤ 1 + p
  pl : 7/25 ≤ p
  ql : 7/25 ≤ q
  rl : 7/25 ≤ r
  sl : 7/25 ≤ s
  pu : p ≤ 7/20
  qu : q ≤ 7/20
  ru : r ≤ 7/20
  su : s ≤ 7/20
  tl : 9/20 ≤ t
  tu : t ≤ 11/20
  ul : 9/20 ≤ u
  uu : u ≤ 11/20

theorem nums (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) :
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
  have w := worst_excess h _ mT (fun U hU => by
    by_cases q : 0 < Ex v h U
    · rcases T.only U hU q with r | r
      · rw [r]
      · rw [r]; exact T.le
    · exact le_trans (not_lt.1 q) T.bab.le) T.bab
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

/-! ## The pieces -/

section
variable (v) (h a b c d : Fin 5)

/-- `W` of [13]. -/
def PW : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ ∃ k al : ℝ, 0 ≤ k ∧ k ≤ Ex v h {h, a, c} ∧ 0 ≤ al ∧
    al ≤ Ex v h {h, a, c} - k ∧ x h = lv v h + k ∧ x d = v {h, d} - x h ∧
    x a = v {h, a} + al - x h ∧
    x b = v {h, b} + (3 * (lv v h - fv v h) + (3 * k - Ex v h {h, a, c} - al) / 2) - x h ∧
    x c = v {h, c} + (3 * k + Ex v h {h, a, c} - al) / 2 - x h}

/-- `lam = u + 1 - t - s`. -/
noncomputable def lam : ℝ := v {h, a, c} + 1 - v {h, a, b} - v {h, d}

/-- `k1 = (p + 2 r - lam) / 3`. -/
noncomputable def k1 : ℝ := (v {h, a} + 2 * v {h, c} - lam v h a b c d) / 3

/-- `k* = 2 f - (2 g + k1) / 3`. -/
noncomputable def ks : ℝ := 2 * fv v h - (2 * lv v h + k1 v h a b c d) / 3

/-- `S'`. -/
def PS : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ x d = v {h, d} - lv v h ∧ x h + x c = v {h, c} ∧
    k1 v h a b c d ≤ x h ∧ x h ≤ lv v h ∧ lam v h a b c d ≤ x a + 2 * x c ∧
    v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b}

/-- `Z_l`. -/
def PZ : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ x d = v {h, d} - lv v h ∧ x a + 2 * x c = lam v h a b c d ∧
    k1 v h a b c d ≤ x h ∧ x h ≤ lv v h ∧ v {h, c} ≤ x h + x c ∧ v {h, a} ≤ x h + x a}

/-- `M_l`. -/
def PM : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ x d = v {h, d} - lv v h ∧
    x h + 2 * x c = 2 * v {h, c} - k1 v h a b c d ∧ ks v h a b c d ≤ x h ∧
    x h ≤ k1 v h a b c d ∧ v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b}

/-- `L_l`. -/
def PL : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ x d = v {h, d} - lv v h ∧ x a = v {h, a} - ks v h a b c d ∧
    x b = v {h, b} - ks v h a b c d ∧ 0 ≤ x h ∧ x h ≤ ks v h a b c d}

/-- The set of a two-bad player. -/
def K2 : Set (Fin 5 → ℝ) :=
  PW v h a b c d ∪ PS v h a b c d ∪ PZ v h a b c d ∪ PM v h a b c d ∪ PL v h a b c d

end

/-- The chain `s2 <= k* <= f <= k1 <= g`, `k1 >= (s2 + g) / 2`. -/
theorem chain (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) :
    v {h, a} + v {h, b} - v {h, a, b} ≤ ks v h a b c d ∧ ks v h a b c d ≤ fv v h ∧
    fv v h ≤ k1 v h a b c d ∧ k1 v h a b c d ≤ lv v h ∧
    (v {h, a} + v {h, b} - v {h, a, b} + lv v h) / 2 ≤ k1 v h a b c d ∧
    ks v h a b c d ≤ k1 v h a b c d ∧
    3 * k1 v h a b c d = v {h, a} + v {h, c} - v {h, a, c} + 2 * lv v h ∧
    3 * ks v h a b c d =
      2 * (v {h, a} + v {h, b} - v {h, a, b}) + 2 * lv v h - k1 v h a b c d := by
  have N := nums H T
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
theorem lower_L (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ K2 v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ K2 v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
  intro z hz zK nl
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  obtain ⟨c1, c2, c3, c4, c5, c6, K, S⟩ := chain H T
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

/-! ## (B1), (B2), (B3), section [13] -/

set_option maxHeartbeats 4000000 in
theorem propsTwo (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d)
    (h1 : Arm v h (lv v h)) : Props v h (K2 v h a b c d) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
    unfold Ex; rw [X_triple h a b nab]; linarith
  have Xab : X v h {h, a, b} = 3 * (lv v h - fv v h) - lv v h := by
    have := Eab; unfold Ex at this; linarith
  have Xac : X v h {h, a, c} = e - lv v h := by rw [he]; unfold Ex; ring
  rw [← he] at DeU e0 eD
  -- a point of `W`
  have mW : ∀ k al : ℝ, 0 ≤ k → k ≤ e → 0 ≤ al → al ≤ e - k →
      ∃ P ∈ K2 v h a b c d, P h = lv v h + k ∧ P a = v {h, a} + al - (lv v h + k) ∧
        P b = v {h, b} + (3 * (lv v h - fv v h) + (3 * k - e - al) / 2) - (lv v h + k) ∧
        P c = v {h, c} + (3 * k + e - al) / 2 - (lv v h + k) ∧
        P d = v {h, d} - (lv v h + k) := by
    intro k al k0 ke al0 ale
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n (lv v h + k) (v {h, a} + al - (lv v h + k))
      (v {h, b} + (3 * (lv v h - fv v h) + (3 * k - e - al) / 2) - (lv v h + k))
      (v {h, c} + (3 * k + e - al) / 2 - (lv v h + k)) (v {h, d} - (lv v h + k))
    have lv0 : 0 ≤ lv v h := by linarith
    refine ⟨_, Or.inl (Or.inl (Or.inl (Or.inl ⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), k, al, k0, by rw [← he]; exact ke, al0,
      by rw [← he]; exact ale, e1, by rw [e5, e1], by rw [e2, e1], by rw [e3, e1, ← he],
      by rw [e4, e1, ← he]⟩))), e1, e2, e3, e4, e5⟩
  refine ⟨fun z hz zK _ nl => lower_L H T z hz zK nl, ?_, ?_, ?_⟩
  · -- (B1)
    intro j jh z hz _ _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have thr : j = b ∨ j = c ∨ lv v h + e ≤ z h → Thr v h j (z h) := by
      intro cnd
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
      have f := three_f (v := v) n
      have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
      rw [S]
      -- the couple is `hab`, `hac`
      have val : X v h {h, a, b} + X v h {h, a, c} + 3 * fv v h = lv v h + e := by
        rw [Xab, Xac]; ring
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
      rcases T.only U (mem U cU mU) bU with rfl | rfl <;>
        rcases T.only U' (mem U' cU' mU') bU' with rfl | rfl
      · exact absurd rfl cp.1
      · rcases cnd with q | q | q
        · exact absurd cp (notbc (Or.inl q))
        · exact absurd cp (notbc (Or.inr q))
        · rw [val]; exact q
      · rcases cnd with q | q | q
        · exact absurd (symm _ _ cp) (notbc (Or.inl q))
        · exact absurd (symm _ _ cp) (notbc (Or.inr q))
        · rw [add_comm (X v h {h, a, c}), val]; exact q
      · exact absurd rfl cp.1
    have jb : j ≠ b := fun q => nt (thr (Or.inl q))
    have jc : j ≠ c := fun q => nt (thr (Or.inr (Or.inl q)))
    have ze : z h < lv v h + e := not_le.1 fun q => nt (thr (Or.inr (Or.inr q)))
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with r | r | r | r | r
    · exact absurd r jh
    · rw [r] at zj
      obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min ze (show z h < v {h, a} - z a by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, e2, -⟩ := mW (x - lv v h) 0 (by linarith) (by linarith) le_rfl
        (by linarith)
      exact ⟨P, Or.inl m, dom_pair ha (by rw [e1, e2]; linarith) (by rw [e1]; linarith)
        (by rw [e2]; linarith)⟩
    · exact absurd r jb
    · exact absurd r jc
    · rw [r] at zj
      obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min ze (show z h < v {h, d} - z d by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, -, -, e5⟩ := mW (x - lv v h) 0 (by linarith) (by linarith) le_rfl
        (by linarith)
      exact ⟨P, Or.inl m, dom_pair hd (by rw [e1, e5]; linarith) (by rw [e1]; linarith)
        (by rw [e5]; linarith)⟩
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
    have L := lv_le h _ (lz h)
    have uns : (S = {h, a, b} ∨ S = {h, a, c}) ∧ z h - lv v h + (z h + z a - v {h, a}) < e := by
      by_contra cn
      apply ns
      have tm : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
        fun x y => tri_mem h x y
      have d0 : fv v h ≤ lv v h := le_max_left _ _
      have le1 : ∀ U ∈ tri h, Ex v h U ≤ 3 * (lv v h - fv v h) := by
        intro U hU
        by_cases q : 0 < Ex v h U
        · rcases T.only U hU q with r | r
          · rw [r, Eab]
          · rw [r, ← he]; exact eD
        · linarith [not_lt.1 q]
      have good : ∀ U ∈ tri h, ∀ U' ∈ tri h, ¬ (0 < Ex v h U ∧ 0 < Ex v h U') →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) := by
        intro U hU U' hU' nb
        by_cases q : 0 < Ex v h U
        · have : Ex v h U' ≤ 0 := not_lt.1 fun q' => nb ⟨q, q'⟩
          linarith [le1 U hU]
        · linarith [le1 U' hU', not_lt.1 q]
      have both : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' → 0 < Ex v h U → 0 < Ex v h U' →
          (U = {h, a, b} ∧ U' = {h, a, c}) ∨ (U = {h, a, c} ∧ U' = {h, a, b}) := by
        intro U hU U' hU' ne q q'
        rcases T.only U hU q with r | r <;> rcases T.only U' hU' q' with r' | r'
        · exact absurd (r.trans r'.symm) ne
        · exact Or.inl ⟨r, r'⟩
        · exact Or.inr ⟨r, r'⟩
        · exact absurd (r.trans r'.symm) ne
      have aab : a ∈ ({h, a, b} : Finset (Fin 5)) := by simp
      have aac : a ∈ ({h, a, c} : Finset (Fin 5)) := by simp
      refine safe_of_excess h1 z (lz h) S Sc hS (fun j k x o nn Se => ?_)
        (fun j k x o nn Se => ?_) (fun j k x o nn Se => ?_)
      all_goals
        have nn0 := nn
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nn0
        obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn0
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm x o (by simp [hx, ho, xo])
        have := good _ m1 _ m2 fun ⟨q, q'⟩ => by
          have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, x, o} := by
            intro c'
            have : j ∈ ({h, x, o} : Finset (Fin 5)) := by rw [← c']; simp
            simp [Ne.symm hj, jx, jo] at this
          have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, x, o} : Finset (Fin 5)) := by
            rcases both _ m1 _ m2 ne q q' with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
            · exact ⟨aab, aac⟩
            · exact ⟨aac, aab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact jx (r1.symm.trans r2)
          · exact jo (r1.symm.trans r2)
          · exact kx (r1.symm.trans r2)
          · exact ko (r1.symm.trans r2)
        linarith
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm j o (by simp [hj, ho, jo])
        have P := P2 h j hj
        by_cases q : 0 < Ex v h {h, j, k} ∧ 0 < Ex v h {h, j, o}
        swap
        · have := good _ m1 _ m2 q
          linarith
        have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, j, o} := by
          intro c'
          have : k ∈ ({h, j, o} : Finset (Fin 5)) := by rw [← c']; simp
          simp [Ne.symm hk, Ne.symm jk, ko] at this
        have cases := both _ m1 _ m2 ne q.1 q.2
        have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, j, o} : Finset (Fin 5)) := by
          rcases cases with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
          · exact ⟨aab, aac⟩
          · exact ⟨aac, aab⟩
        have aj : a = j := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact r1
          · exact r1
          · exact r2
          · exact absurd (r1.symm.trans r2) ko
        have Sm : S = {h, a, b} ∨ S = {h, a, c} := by
          rcases cases with ⟨r1, -⟩ | ⟨r1, -⟩
          · exact Or.inl (Se.trans r1)
          · exact Or.inr (Se.trans r1)
        have big : e ≤ z h - lv v h + (z h + z a - v {h, a}) :=
          not_lt.1 fun c' => cn ⟨Sm, c'⟩
        have sumE : Ex v h {h, j, k} + Ex v h {h, j, o} = 3 * (lv v h - fv v h) + e := by
          rcases cases with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2, Eab, ← he]
          ring
        rw [sumE, ← aj]; linarith
      · have m1 := tm j x (by simp [hj, hx, jx])
        have m2 := tm k o (by simp [hk, ho, ko])
        have := good _ m1 _ m2 fun ⟨q, q'⟩ => by
          have ne : ({h, j, x} : Finset (Fin 5)) ≠ {h, k, o} := by
            intro c'
            have : j ∈ ({h, k, o} : Finset (Fin 5)) := by rw [← c']; simp
            simp [Ne.symm hj, jk, jo] at this
          have am : a ∈ ({h, j, x} : Finset (Fin 5)) ∧ a ∈ ({h, k, o} : Finset (Fin 5)) := by
            rcases both _ m1 _ m2 ne q q' with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
            · exact ⟨aab, aac⟩
            · exact ⟨aac, aab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact jk (r1.symm.trans r2)
          · exact jo (r1.symm.trans r2)
          · exact kx (r2.symm.trans r1)
          · exact xo (r1.symm.trans r2)
        linarith
    -- the dominating point of `W`
    obtain ⟨-, lt⟩ := uns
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
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ q
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

/-! ## Own-piece stability, section [24] (24.5 to 24.7) -/

set_option maxHeartbeats 20000000 in
/-- (I1) for a two-bad player: no core point and no point of `K2` dominates a point of `K2`
through `hab`, `hac` or, below the level, a pair `hj`. -/
theorem ownTwo (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) :
    OwnStable v h (K2 v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  obtain ⟨c1, c2, c3, c4, c5, c6, K, Ks⟩ := chain H T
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
      0 ≤ x d := imp x (hx.elim (fun q => q.1) (impK x))
  have core : x ∈ VNM.core v → lv v h ≤ x h ∧ v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b ∧
      v {h, c} ≤ x h + x c ∧ v {h, d} ≤ x h + x d ∧ v {h, a, b} ≤ x h + x a + x b ∧
      v {h, a, c} ≤ x h + x a + x c := fun q => by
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
    · rw [bads, Finset.mem_filter] at bad
      exact Or.inl (T.only S bad.1 bad.2)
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

#print axioms ownTwo

#print axioms safe_of_excess
#print axioms lower_L
#print axioms propsTwo

/-! ## Witness: external stability of the game `jv`

Players 0 and 1 are two-bad, players 2 and 3 are of type A and player 4 is of type G. -/

theorem jn_two : ∀ p q : Fin 5, p ≠ q → jn {p, q} = 30 := by decide

theorem jn_four : ∀ u : Fin 5, jn (Finset.univ.erase u) = 70 := by decide

theorem jn_three : ∀ U : Finset (Fin 5), U.card = 3 →
    jn U = 50 ∨ (jn U = 55 ∧ (U = {0, 1, 2} ∨ U = {0, 1, 3})) := by decide

theorem witnessTwo : ∃ Kh : Fin 5 → Set (Fin 5 → ℝ),
    Kh 0 = K2 jv 0 1 2 3 4 ∧
    ∀ z ∈ VNM.imputations jv, z ∉ VNM.core jv ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core jv ∪ ⋃ h, Kh h, VNM.Dominates jv x z := by
  have val : ∀ (S : Finset (Fin 5)) (k : ℕ), jn S = k → jv S = k / 100 := by
    intro S k h; unfold jv; rw [h]
  have two : ∀ p q : Fin 5, p ≠ q → jv {p, q} = 30/100 := fun p q h => val _ 30 (jn_two p q h)
  have X0 : ∀ h : Fin 5, ∀ U ∈ tri h, Ex jv h U = jv U - 60/100 + lv jv h := by
    intro h U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  have up : ∀ h : Fin 5, lv jv h ≤ 3/40 := by
    intro h
    refine lv_le h _ ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le := (jregion.three _ c).2
      rw [two h x hx.symm, two h y hy.symm]; linarith
  have lo : ∀ h : Fin 5, 0 ≤ lv jv h := fun h => by
    refine le_trans ?_ (le_max_left _ _)
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  have h1 : ∀ h : Fin 5, Arm jv h (lv jv h) := fun h u hu => by
    rw [two h u hu.symm, val _ 70 (jn_four u)]
    have := lo h
    norm_num
    linarith
  have sp : ∀ h j k x y : Fin 5, [h, j, k, x, y].Nodup → jn {h, j, k} = 55 →
      lv jv h = 3/40 := by
    intro h j k x y n s
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨-, -, hx, hy⟩, -⟩ := n0
    have a := arm_le_lv (v := jv) n
    rw [two h x hx, two h y hy, val _ 55 s] at a
    refine le_antisymm (up h) (le_trans (by norm_num) a)
  have badj : ∀ h : Fin 5, ∀ U ∈ tri h, 0 < Ex jv h U → U = {0, 1, 2} ∨ U = {0, 1, 3} := by
    intro h U hU b
    rw [X0 h U hU] at b
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    rcases jn_three U hU.1.2 with q | q
    · rw [val U 50 q] at b
      have := up h
      norm_num at b
      linarith
    · exact q.2
  have isbad : ∀ h : Fin 5, ∀ U ∈ tri h, jn U = 55 → lv jv h = 3/40 → Ex jv h U = 1/40 := by
    intro h U hU s l
    rw [X0 h U hU, val U 55 s, l]; norm_num
  have l0 := sp 0 1 2 3 4 (by decide) (by decide)
  have l1 := sp 1 0 2 3 4 (by decide) (by decide)
  have l2 := sp 2 0 1 3 4 (by decide) (by decide)
  have l3 := sp 3 0 1 2 4 (by decide) (by decide)
  have T0 : TwoBad jv 0 1 2 3 4 := by
    have e2 := isbad 0 {0, 1, 2} (by decide) (by decide) l0
    have e3 := isbad 0 {0, 1, 3} (by decide) (by decide) l0
    exact ⟨by decide, by rw [e2]; norm_num, by rw [e3]; norm_num, by rw [e2, e3],
      fun U hU b => badj 0 U hU b⟩
  have T1 : TwoBad jv 1 0 2 3 4 := by
    have a : ({1, 0, 2} : Finset (Fin 5)) = {0, 1, 2} := by decide
    have b : ({1, 0, 3} : Finset (Fin 5)) = {0, 1, 3} := by decide
    have e2 := isbad 1 {0, 1, 2} (by decide) (by decide) l1
    have e3 := isbad 1 {0, 1, 3} (by decide) (by decide) l1
    refine ⟨by decide, by rw [a, e2]; norm_num, by rw [b, e3]; norm_num,
      by rw [a, b, e2, e3], fun U hU q => by rw [a, b]; exact badj 1 U hU q⟩
  have A2 : TypeA jv 2 0 1 3 4 := by
    have a : ({2, 0, 1} : Finset (Fin 5)) = {0, 1, 2} := by decide
    have e2 := isbad 2 {0, 1, 2} (by decide) (by decide) l2
    have no : (2 : Fin 5) ∉ ({0, 1, 3} : Finset (Fin 5)) := by decide
    refine ⟨by decide, by rw [a, e2]; norm_num, fun U hU q => ?_⟩
    rcases badj 2 U hU q with r | r
    · rw [a]; exact r
    · simp only [tri, Finset.mem_filter] at hU
      exact absurd (r ▸ hU.2) no
  have A3 : TypeA jv 3 0 1 2 4 := by
    have a : ({3, 0, 1} : Finset (Fin 5)) = {0, 1, 3} := by decide
    have e3 := isbad 3 {0, 1, 3} (by decide) (by decide) l3
    have no : (3 : Fin 5) ∉ ({0, 1, 2} : Finset (Fin 5)) := by decide
    refine ⟨by decide, by rw [a, e3]; norm_num, fun U hU q => ?_⟩
    rcases badj 3 U hU q with r | r
    · simp only [tri, Finset.mem_filter] at hU
      exact absurd (r ▸ hU.2) no
    · rw [a]; exact r
  have G4 : ∀ U ∈ tri 4, Ex jv 4 U ≤ 0 := by
    intro U hU
    by_contra c
    have no1 : (4 : Fin 5) ∉ ({0, 1, 2} : Finset (Fin 5)) := by decide
    have no2 : (4 : Fin 5) ∉ ({0, 1, 3} : Finset (Fin 5)) := by decide
    have q := badj 4 U hU (not_le.1 c)
    simp only [tri, Finset.mem_filter] at hU
    rcases q with r | r
    · exact no1 (r ▸ hU.2)
    · exact no2 (r ▸ hU.2)
  refine ⟨![K2 jv 0 1 2 3 4, K2 jv 1 0 2 3 4, ArmA jv 2 0 1 3 4, ArmA jv 3 0 1 2 4,
    Seg' jv 4 0], rfl, external_of_props jregion.toGame jh5 _ fun h => ?_⟩
  fin_cases h
  · exact propsTwo jregion.toGame T0 (h1 0)
  · exact propsTwo jregion.toGame T1 (h1 1)
  · exact propsA jregion.toGame A2 (h1 2)
  · exact propsA jregion.toGame A3 (h1 3)
  · exact propsG jregion.toGame (by decide) G4 (h1 4)

#print axioms witnessTwo

end VNM.Tops
