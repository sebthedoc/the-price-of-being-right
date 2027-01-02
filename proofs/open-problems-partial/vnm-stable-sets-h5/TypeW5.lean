import TwoBad5

/-!
# Types N and D: the upper piece `W` and (B1), (B2), (B3) (THEOREM-H5 draft 6, [21])

Player `h` with the bad triples `hab` (excess `Delta`, the largest), `hac` (`e2`), `hbc`
(`e3 <= e2`); `d` is the fourth partner.  `E = e2 + e3 - Delta`.  The partners are indexed by
`Fin 3` (`0, 1, 2 = a, b, c`), `ex i` is the excess of the bad triple without partner `i`, and
`s i = v(T_i) - x(T_i)`.

`props_W`: with any lower set `Low` that has (L), `W ∪ Low` has (L), (B1), (B2), (B3).  The lower
pieces of type D (`E >= 0`) and of type N (`E < 0`) are not in this file.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

structure ThreeBad (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bab : 0 < Ex v h {h, a, b}
  bac : 0 < Ex v h {h, a, c}
  bbc : 0 < Ex v h {h, b, c}
  le1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  le2 : Ex v h {h, b, c} ≤ Ex v h {h, a, c}
  only : ∀ U ∈ tri h, 0 < Ex v h U → U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, b, c}

namespace W3

section
variable (v) (h a b c d : Fin 5)

/-- The partner of index `i`. -/
def P : Fin 3 → Fin 5 := ![a, b, c]

/-- The excess of the bad triple without partner `i`. -/
noncomputable def ex : Fin 3 → ℝ := ![Ex v h {h, b, c}, Ex v h {h, a, c}, Ex v h {h, a, b}]

noncomputable def De : ℝ := Ex v h {h, a, b}

noncomputable def EE : ℝ := Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b}

/-- The piece `W` of [21]: `x_h = l + k`, `x_d = w_d - x_h`, `x(h p_i) - w(p_i) =
Delta - ex i + 2k + s i >= 0`, two of the `s i` equal to `mu >= 0` and the third `<= 0`. -/
def W : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ ∃ (k : ℝ) (s : Fin 3 → ℝ), 0 ≤ k ∧ k ≤ Ex v h {h, a, c} ∧
    (∃ (t : Fin 3) (mu : ℝ), (∀ i, i ≠ t → s i = mu) ∧ 0 ≤ mu ∧ s t ≤ 0) ∧
    s 0 + s 1 + s 2 = EE v h a b c - 3 * k ∧ x h = lv v h + k ∧ x d = v {h, d} - x h ∧
    ∀ i, 0 ≤ De v h a b - ex v h a b c i + 2 * k + s i ∧
      x (P a b c i) = v {h, P a b c i} +
        (De v h a b - ex v h a b c i + 2 * k + s i) - x h}

end

/-- The numbers used everywhere. -/
structure Facts (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  g2 : 2 * lv v h = v {h, c} + v {h, d} + v {h, a, b} - 1
  f3 : 3 * fv v h = v {h, a} + v {h, b} + v {h, c} + v {h, d} - 1
  dD : Ex v h {h, a, b} = 3 * (lv v h - fv v h)
  Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h
  Eac : Ex v h {h, a, c} = v {h, a, c} - v {h, a} - v {h, c} + lv v h
  Ebc : Ex v h {h, b, c} = v {h, b, c} - v {h, b} - v {h, c} + lv v h
  g0 : 0 ≤ lv v h
  g1 : lv v h ≤ 1/8
  s2 : Ex v h {h, a, b} ≤ lv v h - 1/100
  wa : 7/25 ≤ v {h, a}
  wb : 7/25 ≤ v {h, b}
  wc : 7/25 ≤ v {h, c}
  wd : 7/25 ≤ v {h, d}

theorem facts (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) :
    Facts v h a b c d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
  have n4 : [h, a, c].Nodup := by simp [ha, hc, ac]
  have n5 : [h, b, c].Nodup := by simp [hb, hc, bc]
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
  have Ebc : Ex v h {h, b, c} = v {h, b, c} - v {h, b} - v {h, c} + lv v h := by
    unfold Ex; rw [X_triple h b c n5]
  have dD := w
  have g2 : 2 * lv v h = v {h, c} + v {h, d} + v {h, a, b} - 1 := by
    rw [Eab] at w; linarith
  have g1 : lv v h ≤ 1/8 := by linarith [w3.2, w4.2, t1.2]
  have fl : fv v h ≤ lv v h := le_max_left _ _
  have g0 : 0 ≤ lv v h := by linarith [w1.1, w2.1, w3.1, w4.1, f]
  exact
    { g2 := g2, f3 := f, dD := dD, Eab := Eab, Eac := Eac, Ebc := Ebc, g0 := g0, g1 := g1,
      s2 := by linarith [w1.1, w2.1, t1.2], wa := w1.1, wb := w2.1, wc := w3.1, wd := w4.1 }

theorem partners {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) :
    (∀ i, h ≠ P a b c i) ∧ (∀ i, P a b c i ≠ d) ∧ Function.Injective (P a b c) ∧ h ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  refine ⟨fun i => by fin_cases i <;> simpa [P], fun i => by fin_cases i <;> simpa [P],
    fun i j e => ?_, hd⟩
  fin_cases i <;> fin_cases j <;> simp [P, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc] at e ⊢

theorem sum_three {f : Fin 3 → ℝ} {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    f 0 + f 1 + f 2 = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at ij ik jk ⊢ <;> ring

theorem sum_partners {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) (x : Fin 5 → ℝ) :
    ∑ i, x i = x h + x (P a b c 0) + x (P a b c 1) + x (P a b c 2) + x d := by
  rw [sum5 x n]; rfl

theorem ex_sum (v : Finset (Fin 5) → ℝ) (h a b c : Fin 5) :
    ex v h a b c 0 + ex v h a b c 1 + ex v h a b c 2 = EE v h a b c + 2 * De v h a b := by
  simp only [ex, EE, De, Matrix.cons_val]; ring

/-- `ex i` is the excess of the triple of `h` with the two other partners. -/
theorem ex_tri {h a b c : Fin 5} {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Ex v h {h, P a b c j, P a b c k} = ex v h a b c i := by
  have sw : ∀ x y : Fin 5, ({h, x, y} : Finset (Fin 5)) = {h, y, x} := fun x y => by
    rw [Finset.pair_comm]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at ij ik jk <;>
    simp [ex, P] <;> rw [sw]

/-- A point of `W`. -/
theorem mk (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (k : ℝ) (s : Fin 3 → ℝ)
    (k0 : 0 ≤ k) (ke : k ≤ Ex v h {h, a, c})
    (two : ∃ (t : Fin 3) (mu : ℝ), (∀ i, i ≠ t → s i = mu) ∧ 0 ≤ mu ∧ s t ≤ 0)
    (tot : s 0 + s 1 + s 2 = EE v h a b c - 3 * k)
    (rho : ∀ i, 0 ≤ De v h a b - ex v h a b c i + 2 * k + s i) :
    ∃ x ∈ W v h a b c d, x h = lv v h + k ∧ x d = v {h, d} - (lv v h + k) ∧
      ∀ i, x (P a b c i) = v {h, P a b c i} +
        (De v h a b - ex v h a b c i + 2 * k + s i) - (lv v h + k) := by
  have n := T.nodup
  have F := facts H T
  obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n (lv v h + k)
    (v {h, a} + (De v h a b - ex v h a b c 0 + 2 * k + s 0) - (lv v h + k))
    (v {h, b} + (De v h a b - ex v h a b c 1 + 2 * k + s 1) - (lv v h + k))
    (v {h, c} + (De v h a b - ex v h a b c 2 + 2 * k + s 2) - (lv v h + k))
    (v {h, d} - (lv v h + k))
  have top : lv v h + k ≤ 1/4 := by
    have := T.le1; linarith [F.g1, F.s2]
  have ep : ∀ i, (pt h a b c (lv v h + k)
      (v {h, a} + (De v h a b - ex v h a b c 0 + 2 * k + s 0) - (lv v h + k))
      (v {h, b} + (De v h a b - ex v h a b c 1 + 2 * k + s 1) - (lv v h + k))
      (v {h, c} + (De v h a b - ex v h a b c 2 + 2 * k + s 2) - (lv v h + k))
      (v {h, d} - (lv v h + k))) (P a b c i) =
      v {h, P a b c i} + (De v h a b - ex v h a b c i + 2 * k + s i) - (lv v h + k) := by
    intro i; fin_cases i
    · exact e2
    · exact e3
    · exact e4
  have es := ex_sum v h a b c
  have f3 := F.f3
  have dD := F.dD
  have dd : De v h a b = Ex v h {h, a, b} := rfl
  refine ⟨_, ⟨imp_of H n _ ?_ ?_ ?_ ?_ ?_ ?_, k, s, k0, ke, two, tot, e1, by rw [e5, e1],
    fun i => ⟨rho i, by rw [ep i, e1]⟩⟩, e1, e5, ep⟩
  · rw [e1, e2, e3, e4, e5]
    have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    rw [dd] at es ⊢
    linarith
  · rw [e1]; linarith [F.g0]
  · rw [e2]; have := rho 0; linarith [F.wa]
  · rw [e3]; have := rho 1; linarith [F.wb]
  · rw [e4]; have := rho 2; linarith [F.wc]
  · rw [e5]; linarith [F.wd]

/-- A point of `W` with `k <= e2` dominates `z` through the triple without partner `i` if
`s i >= 0`. -/
theorem dom_T (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) {x z : Fin 5 → ℝ}
    {k : ℝ} {s : Fin 3 → ℝ} {i j l : Fin 3} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (tot : s 0 + s 1 + s 2 = EE v h a b c - 3 * k) (xh : x h = lv v h + k)
    (xp : ∀ i, x (P a b c i) = v {h, P a b c i} +
        (De v h a b - ex v h a b c i + 2 * k + s i) - (lv v h + k))
    (si : 0 ≤ s i) (gh : z h < x h) (gj : z (P a b c j) < x (P a b c j))
    (gl : z (P a b c l) < x (P a b c l)) : VNM.Dominates v x z := by
  obtain ⟨hp, -, inj, -⟩ := partners T.nodup
  have nd : [h, P a b c j, P a b c l].Nodup := by
    simp [hp j, hp l, inj.ne jl]
  refine dom_triple nd ?_ gh gj gl
  have e := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) ij il jl
  unfold Ex at e
  rw [X_triple _ _ _ nd] at e
  have es := ex_sum v h a b c
  have s1 := sum_three (f := ex v h a b c) ij il jl
  have s2 := sum_three (f := s) ij il jl
  rw [xh, xp j, xp l]
  linarith

theorem order (f : Fin 3 → ℝ) : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i ≤ f j ∧ f j ≤ f k := by
  rcases le_total (f 0) (f 1) with a | a <;> rcases le_total (f 1) (f 2) with b | b <;>
    rcases le_total (f 0) (f 2) with c | c
  all_goals first
    | exact ⟨0, 1, 2, by decide, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨0, 2, 1, by decide, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨1, 0, 2, by decide, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨1, 2, 0, by decide, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨2, 0, 1, by decide, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨2, 1, 0, by decide, by decide, by decide, by linarith, by linarith⟩

/-- The threshold of `h` at the partner `j` is met. -/
theorem thr (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (h1 : Arm v h (lv v h)) (t : ℝ) (j : Fin 5) (lt : Lev v h t)
    (ta : j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ t)
    (tb : j = b → lv v h + Ex v h {h, b, c} ≤ t)
    (tc : j = c → lv v h + EE v h a b c ≤ t)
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
  -- which partners can make each couple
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
  have e2 := T.le1
  have e3 := T.le2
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
  have C2 : Couple h j {h, a, b} {h, b, c} →
      X v h {h, a, b} + X v h {h, b, c} + 3 * fv v h ≤ t := by
    intro c1
    rw [sw a b] at c1
    have q := share b a c hb ha hc (Ne.symm ab) bc ac c1 jh
    rcases jm with r | r | r | r
    · exact absurd r q.1
    · have := tb r; rw [XE, XE]; linarith
    · exact absurd r q.2
    · have := ta (Or.inr r); rw [XE, XE]; linarith
  have C3 : Couple h j {h, a, c} {h, b, c} →
      X v h {h, a, c} + X v h {h, b, c} + 3 * fv v h ≤ t := by
    intro c1
    rw [sw a c, sw b c] at c1
    have q := share c a b hc ha hb (Ne.symm ac) (Ne.symm bc) ab c1 jh
    have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    rcases jm with r | r | r | r
    · exact absurd r q.1
    · exact absurd r q.2
    · have := tc r; rw [XE, XE]; linarith
    · have := ta (Or.inr r); rw [XE, XE]; linarith
  rcases T.only U (mem U cU mU) bU with r | r | r <;>
    rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r' <;> rw [r, r'] at cp symm ⊢
  · exact absurd rfl cp.1
  · exact C1 cp
  · exact C2 cp
  · rw [add_comm (X v h {h, a, c})]; exact C1 (symm cp)
  · exact absurd rfl cp.1
  · exact C3 cp
  · rw [add_comm (X v h {h, b, c})]; exact C2 (symm cp)
  · rw [add_comm (X v h {h, b, c})]; exact C3 (symm cp)
  · exact absurd rfl cp.1

set_option maxHeartbeats 2000000 in
/-- (B1), (B2), (B3) of [21] for `W`, with (L) for the lower pieces `Low` as a hypothesis. -/
theorem props_W (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (h1 : Arm v h (lv v h)) (Low : Set (Fin 5 → ℝ))
    (hL : ∀ z ∈ VNM.imputations v, z ∉ W v h a b c d ∪ Low → ¬ Lev v h (z h) →
      ∃ x ∈ (W v h a b c d ∪ Low) ∪ VNM.core v, VNM.Dominates v x z) :
    Props v h (W v h a b c d ∪ Low) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  obtain ⟨hp, pd, inj, -⟩ := partners n
  have e2 := T.le1
  have e3 := T.le2
  have e30 := T.bbc
  have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  have dd : De v h a b = Ex v h {h, a, b} := rfl
  have x0 : ex v h a b c 0 = Ex v h {h, b, c} := rfl
  have x1 : ex v h a b c 1 = Ex v h {h, a, c} := rfl
  have x2 : ex v h a b c 2 = Ex v h {h, a, b} := rfl
  have P0 : P a b c 0 = a := rfl
  have P1 : P a b c 1 = b := rfl
  have P2' : P a b c 2 = c := rfl
  refine ⟨fun z hz zK _ nl => hL z hz zK nl, ?_, ?_, ?_⟩
  · -- (B1)
    intro j jh z hz _ _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have jm : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    -- a point of `W` with `rho = 0` at the partner of index `i`
    have use : ∀ (i j1 j2 : Fin 3), i ≠ j1 → i ≠ j2 → j1 ≠ j2 → j = P a b c i →
        ∀ cap : ℝ, z h - lv v h < cap → cap ≤ Ex v h {h, a, c} →
        (∀ k, z h - lv v h < k → k < cap →
          0 ≤ (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 ∧
          ex v h a b c i - De v h a b - 2 * k ≤ 0) →
        ∃ x ∈ (W v h a b c d ∪ Low) ∪ VNM.core v, VNM.Dominates v x z := by
      intro i j1 j2 i1 i2 i12 ji cap cl ce ok
      have zj' : z h + z (P a b c i) < v {h, P a b c i} := ji ▸ zj
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min cl (show z h - lv v h < v {h, P a b c i} - z (P a b c i) - lv v h by linarith))
      have a1 := k2.trans_le (min_le_left _ _)
      have a2 := k2.trans_le (min_le_right _ _)
      obtain ⟨o1, o2⟩ := ok k k1 a1
      obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun t => if t = i then
          ex v h a b c i - De v h a b - 2 * k else
          (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 := ⟨_, rfl⟩
      have si : s i = ex v h a b c i - De v h a b - 2 * k := by simp [hs]
      have so : ∀ t, t ≠ i → s t =
          (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 := fun t q => by
        simp [hs, q]
      have tot : s 0 + s 1 + s 2 = EE v h a b c - 3 * k := by
        rw [sum_three (f := s) i1 i2 i12, si, so j1 i1.symm, so j2 i2.symm]; ring
      have kk : 0 ≤ k := by linarith
      have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * k + s t := by
        intro t
        by_cases q : t = i
        · rw [q, si]; linarith
        · rw [so t q]
          have : ex v h a b c t ≤ De v h a b := by
            fin_cases t
            exacts [e3.trans e2, e2, le_rfl]
          linarith
      obtain ⟨x, mx, xh, -, xp⟩ := mk H T k s kk (by linarith)
        ⟨i, _, so, o1, by rw [si]; exact o2⟩ tot rho
      have xi : x (P a b c i) = v {h, P a b c i} - (lv v h + k) := by
        rw [xp i, si]; ring
      refine ⟨x, Or.inl (Or.inl mx), ?_⟩
      rw [ji] at zj
      exact dom_pair (hp i) (by rw [xh, xi]; linarith) (by rw [xh]; linarith)
        (by rw [xi]; linarith)
    have nt' : ¬ ((j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) ∧
        (j = b → lv v h + Ex v h {h, b, c} ≤ z h) ∧
        (j = c → lv v h + EE v h a b c ≤ z h)) := fun ⟨q1, q2, q3⟩ =>
      nt (thr H T h1 (z h) j lz q1 q2 q3 jm)
    rcases jm with r | r | r | r
    · have low : z h < lv v h + Ex v h {h, a, c} := by
        refine not_le.1 fun q => nt' ⟨fun _ => q, fun q' => ?_, fun q' => ?_⟩
        · exact absurd (r.symm.trans q') ab
        · exact absurd (r.symm.trans q') ac
      refine use 0 1 2 (by decide) (by decide) (by decide) (r.trans P0.symm)
        (Ex v h {h, a, c}) (by linarith) le_rfl (fun k k1 k2 => ?_)
      rw [x0, dd, E]
      constructor <;> linarith
    · have low : z h < lv v h + Ex v h {h, b, c} := by
        refine not_le.1 fun q => nt' ⟨fun q' => ?_, fun _ => q, fun q' => ?_⟩
        · rcases q' with q' | q'
          · exact absurd (q'.symm.trans r) ab
          · exact absurd (r.symm.trans q') bd
        · exact absurd (r.symm.trans q') bc
      refine use 1 0 2 (by decide) (by decide) (by decide) (r.trans P1.symm)
        (Ex v h {h, b, c}) (by linarith) e3 (fun k k1 k2 => ?_)
      rw [x1, dd, E]
      constructor <;> linarith
    · have low : z h < lv v h + EE v h a b c := by
        refine not_le.1 fun q => nt' ⟨fun q' => ?_, fun q' => ?_, fun _ => q⟩
        · rcases q' with q' | q'
          · exact absurd (q'.symm.trans r) ac
          · exact absurd (r.symm.trans q') cd
        · exact absurd (q'.symm.trans r) bc
      refine use 2 0 1 (by decide) (by decide) (by decide) (r.trans P2'.symm)
        (EE v h a b c) (by linarith) (by rw [E]; linarith) (fun k k1 k2 => ?_)
      rw [x2, dd]
      constructor <;> linarith
    · -- the fourth partner: `x(hd) = v(hd)` on all of `W`
      have low : z h < lv v h + Ex v h {h, a, c} := by
        refine not_le.1 fun q => nt' ⟨fun _ => q, fun q' => ?_, fun q' => ?_⟩
        · exact absurd (q'.symm.trans r) bd
        · exact absurd (q'.symm.trans r) cd
      rw [r] at zj
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min (show z h - lv v h < Ex v h {h, a, c} by linarith)
          (show z h - lv v h < v {h, d} - z d - lv v h by linarith))
      have a1 := k2.trans_le (min_le_left _ _)
      have a2 := k2.trans_le (min_le_right _ _)
      have kk : 0 ≤ k := by linarith
      obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun t => if t = 0 then
          Ex v h {h, b, c} - Ex v h {h, a, b} - 2 * k else (Ex v h {h, a, c} - k) / 2 := ⟨_, rfl⟩
      have s0 : s 0 = Ex v h {h, b, c} - Ex v h {h, a, b} - 2 * k := by simp [hs]
      have s1 : s 1 = (Ex v h {h, a, c} - k) / 2 := by simp [hs]
      have s2 : s 2 = (Ex v h {h, a, c} - k) / 2 := by simp [hs]
      have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * k + s t := by
        intro t
        fin_cases t <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [x0, dd, s0]; linarith
        · rw [x1, dd, s1]; linarith
        · rw [x2, dd, s2]; linarith
      obtain ⟨x, mx, xh, xd, -⟩ := mk H T k s kk a1.le
        ⟨0, (Ex v h {h, a, c} - k) / 2, fun i q => by simp [hs, q], by linarith,
          by rw [s0]; linarith⟩ (by rw [s0, s1, s2, E]; ring) rho
      exact ⟨x, Or.inl (Or.inl mx), dom_pair hd (by rw [xh, xd]; linarith) (by rw [xh]; linarith)
        (by rw [xd]; linarith)⟩
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have zs : z h + z (P a b c 0) + z (P a b c 1) + z (P a b c 2) + z d = 1 := by
      rw [← sum_partners n z, hz.1, H.univ]
    have L := lv_le h _ (lz h)
    obtain ⟨k0, hk0⟩ : ∃ w, w = z h - lv v h := ⟨_, rfl⟩
    have k00 : 0 ≤ k0 := by linarith
    obtain ⟨sig, hsig⟩ : ∃ w : Fin 3 → ℝ, w = fun i => z h + z (P a b c i) - v {h, P a b c i} :=
      ⟨_, rfl⟩
    have sige : ∀ i, sig i = z h + z (P a b c i) - v {h, P a b c i} := fun i => by rw [hsig]
    have sig0 : ∀ i, 0 ≤ sig i := fun i => by rw [sige]; linarith [P2 h _ (hp i)]
    obtain ⟨r, hr⟩ : ∃ w, w = z h + z d - v {h, d} := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; linarith [P2 h d hd]
    have total : sig 0 + sig 1 + sig 2 + r = De v h a b + 3 * k0 := by
      have f3 := F.f3
      have dD := F.dD
      rw [sige, sige, sige, dd, P0, P1, P2'] at *
      linarith
    -- the couple through which `h` is unsafe
    have uns : ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        k0 + sig i < ex v h a b c j + ex v h a b c l - De v h a b := by
      by_contra cn
      apply ns
      have tm : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
        fun x y => tri_mem h x y
      have bmax : ∀ U ∈ tri h, Ex v h U ≤ 3 * (lv v h - fv v h) := by
        intro U hU
        have d0 : fv v h ≤ lv v h := le_max_left _ _
        by_cases q : 0 < Ex v h U
        · rcases T.only U hU q with r' | r' | r' <;> rw [r']
          · exact F.dD.le
          · exact e2.trans F.dD.le
          · exact (e3.trans e2).trans F.dD.le
        · linarith [not_lt.1 q]
      have good : ∀ U ∈ tri h, ∀ U' ∈ tri h, ¬ (0 < Ex v h U ∧ 0 < Ex v h U') →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) := by
        intro U hU U' hU' nb
        by_cases q : 0 < Ex v h U
        · have : Ex v h U' ≤ 0 := not_lt.1 fun q' => nb ⟨q, q'⟩
          linarith [bmax U hU]
        · linarith [bmax U' hU', not_lt.1 q]
      -- a bad triple of `h` has two of `a`, `b`, `c` as partners
      have inK : ∀ x y : Fin 5, [h, x, y].Nodup → 0 < Ex v h {h, x, y} →
          (∃ i, x = P a b c i) ∧ (∃ i, y = P a b c i) := by
        intro x y nd q
        have nd0 := nd
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nd0
        obtain ⟨⟨hx, hy⟩, xy⟩ := nd0
        have key : ∀ w : Fin 5, w ∈ ({h, x, y} : Finset (Fin 5)) → h ≠ w →
            ({h, x, y} : Finset (Fin 5)) = {h, a, b} ∨ ({h, x, y} : Finset (Fin 5)) = {h, a, c} ∨
              ({h, x, y} : Finset (Fin 5)) = {h, b, c} → ∃ i, w = P a b c i := by
          intro w mw hw q'
          have : w = a ∨ w = b ∨ w = c := by
            rcases q' with q' | q' | q' <;> rw [q'] at mw <;>
              simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hw, false_or] at mw
            · exact mw.elim Or.inl (fun e => Or.inr (Or.inl e))
            · exact mw.elim Or.inl (fun e => Or.inr (Or.inr e))
            · exact Or.inr mw
          rcases this with e | e | e
          exacts [⟨0, e⟩, ⟨1, e⟩, ⟨2, e⟩]
        have o := T.only _ (tm x y nd) q
        exact ⟨key x (by simp) hx o, key y (by simp) hy o⟩
      have d0 : fv v h ≤ lv v h := le_max_left _ _
      refine safe_of_excess h1 z (lz h) S Sc hS (fun j k x o nn Se => ?_)
        (fun j k x o nn Se => ?_) (fun j k x o nn Se => ?_)
      all_goals
        have nn0 := nn
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nn0
        obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn0
      -- disjoint partner pairs are never both bad
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm x o (by simp [hx, ho, xo])
        have := good _ m1 _ m2 fun ⟨q, q'⟩ => by
          obtain ⟨⟨i1, r1⟩, ⟨i2, r2⟩⟩ := inK j k (by simp [hj, hk, jk]) q
          obtain ⟨⟨i3, r3⟩, ⟨i4, r4⟩⟩ := inK x o (by simp [hx, ho, xo]) q'
          have : ∀ i1 i2 i3 i4 : Fin 3, i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 →
              i3 ≠ i4 → False := fun _ _ _ _ _ _ _ _ _ _ => by omega
          exact this i1 i2 i3 i4 (fun e => jk (by rw [r1, r2, e]))
            (fun e => jx (by rw [r1, r3, e])) (fun e => jo (by rw [r1, r4, e]))
            (fun e => kx (by rw [r2, r3, e])) (fun e => ko (by rw [r2, r4, e]))
            (fun e => xo (by rw [r3, r4, e]))
        linarith
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm j o (by simp [hj, ho, jo])
        have Pj := P2 h j hj
        by_cases q : 0 < Ex v h {h, j, k} ∧ 0 < Ex v h {h, j, o}
        swap
        · have := good _ m1 _ m2 q
          linarith
        obtain ⟨⟨i, ri⟩, ⟨i2, r2⟩⟩ := inK j k (by simp [hj, hk, jk]) q.1
        obtain ⟨-, ⟨i3, r3⟩⟩ := inK j o (by simp [hj, ho, jo]) q.2
        have ii2 : i ≠ i2 := fun e => jk (by rw [ri, r2, e])
        have ii3 : i ≠ i3 := fun e => jo (by rw [ri, r3, e])
        have i23 : i2 ≠ i3 := fun e => ko (by rw [r2, r3, e])
        have q1 : Ex v h {h, j, k} = ex v h a b c i3 := by
          rw [ri, r2]; exact ex_tri ii3.symm i23.symm ii2
        have q2 : Ex v h {h, j, o} = ex v h a b c i2 := by
          rw [ri, r3]; exact ex_tri ii2.symm i23 ii3
        have big : ex v h a b c i3 + ex v h a b c i2 - De v h a b ≤ k0 + sig i :=
          not_lt.1 fun c' => cn ⟨i, i3, i2, ii3, ii2, i23.symm, c'⟩
        have dD := F.dD
        rw [q1, q2]
        rw [sige, ← ri] at big
        rw [dd] at big
        linarith
      · have m1 := tm j x (by simp [hj, hx, jx])
        have m2 := tm k o (by simp [hk, ho, ko])
        have := good _ m1 _ m2 fun ⟨q, q'⟩ => by
          obtain ⟨⟨i1, r1⟩, ⟨i2, r2⟩⟩ := inK j x (by simp [hj, hx, jx]) q
          obtain ⟨⟨i3, r3⟩, ⟨i4, r4⟩⟩ := inK k o (by simp [hk, ho, ko]) q'
          have : ∀ i1 i2 i3 i4 : Fin 3, i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 →
              i3 ≠ i4 → False := fun _ _ _ _ _ _ _ _ _ _ => by omega
          exact this i1 i2 i3 i4 (fun e => jx (by rw [r1, r2, e]))
            (fun e => jk (by rw [r1, r3, e])) (fun e => jo (by rw [r1, r4, e]))
            (fun e => kx (by rw [r3, r2, e])) (fun e => xo (by rw [r2, r4, e]))
            (fun e => ko (by rw [r3, r4, e]))
        linarith
    -- the dominating point
    obtain ⟨i0, j0, l0, i0j, i0l, j0l, lt⟩ := uns
    obtain ⟨FF, hFF⟩ : ∃ w, w = EE v h a b c - 3 * k0 := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ w : Fin 3 → ℝ, w = fun i => ex v h a b c i + sig i - De v h a b - 2 * k0 :=
      ⟨_, rfl⟩
    have Ae : ∀ i, A i = ex v h a b c i + sig i - De v h a b - 2 * k0 := fun i => by rw [hA]
    have es := ex_sum v h a b c
    have Asum : A 0 + A 1 + A 2 = FF - r := by rw [Ae, Ae, Ae]; linarith
    have exD : ∀ t, ex v h a b c t ≤ De v h a b := by
      intro t; fin_cases t
      exacts [e3.trans e2, e2, le_rfl]
    have below : A i0 < FF := by
      have := sum_three (f := ex v h a b c) i0j i0l j0l
      rw [Ae]; linarith
    have k0e : k0 < Ex v h {h, a, c} := by
      have two : ex v h a b c j0 + ex v h a b c l0 - De v h a b ≤ Ex v h {h, a, c} := by
        have : ∀ j l : Fin 3, j ≠ l →
            ex v h a b c j + ex v h a b c l - De v h a b ≤ Ex v h {h, a, c} := by
          intro j l q
          fin_cases j <;> fin_cases l <;> simp at q <;>
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, x0, x1, x2, dd] <;>
            linarith
        exact this j0 l0 j0l
      linarith [sig0 i0]
    obtain ⟨i1, i2, i3, i12, i13, i23, o1, o2⟩ := order A
    have A1F : A i1 < FF := by
      have : A i1 ≤ A i0 := by
        have : ∀ t : Fin 3, t = i1 ∨ t = i2 ∨ t = i3 := by
          intro t
          have : ∀ a b c t : Fin 3, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
          exact this i1 i2 i3 t i12 i13 i23
        rcases this i0 with q | q | q <;> rw [q]
        exacts [o1, o1.trans o2]
      linarith
    have Asum' : A i1 + A i2 + A i3 = FF - r := by
      rw [← sum_three (f := A) i12 i13 i23]; exact Asum
    -- `x` exceeds `z` at `h` and at the partner `i` if `s i > A i - eta`
    have zp : ∀ i, z (P a b c i) = v {h, P a b c i} +
        (De v h a b - ex v h a b c i + 2 * k0 + A i) - z h := fun i => by
      rw [Ae, sige]; ring
    have zsi : ∀ i, 0 ≤ De v h a b - ex v h a b c i + 2 * k0 + A i := fun i => by
      have := sig0 i
      rw [Ae]; linarith
    have finish : ∀ (eta : ℝ) (s : Fin 3 → ℝ), 0 < eta → eta < Ex v h {h, a, c} - k0 →
        (∃ (t : Fin 3) (mu : ℝ), (∀ i, i ≠ t → s i = mu) ∧ 0 ≤ mu ∧ s t ≤ 0) →
        s 0 + s 1 + s 2 = EE v h a b c - 3 * (k0 + eta) →
        A i1 - eta < s i1 → A i2 - eta < s i2 → 0 ≤ s i3 →
        ∃ x ∈ (W v h a b c d ∪ Low) ∪ VNM.core v, VNM.Dominates v x z := by
      intro eta s eta0 eta1 two tot g1 g2 g3
      have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * (k0 + eta) + s t := by
        intro t
        have : ∀ a b c t : Fin 3, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
        rcases this i1 i2 i3 t i12 i13 i23 with q | q | q <;> rw [q]
        · linarith [zsi i1]
        · linarith [zsi i2]
        · linarith [exD i3]
      obtain ⟨x, mx, xh, -, xp⟩ := mk H T (k0 + eta) s (by linarith) (by linarith) two tot rho
      refine ⟨x, Or.inl (Or.inl mx), dom_T H T i13.symm i23.symm i12 tot xh xp g3
        (by rw [xh]; linarith) ?_ ?_⟩
      · rw [zp i1, xp i1]; linarith
      · rw [zp i2, xp i2]; linarith
    by_cases pos : 0 < A i1
    · -- `a_1 > 0`
      have a2 : A i2 < FF / 2 := by linarith
      obtain ⟨eta, eta0, eta1⟩ := exists_between (show (0:ℝ) <
          min (Ex v h {h, a, c} - k0) (min (FF - 2 * A i2) (FF / 3)) from
        lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      have b1 := eta1.trans_le (min_le_left _ _)
      have b2 := eta1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have b3 := eta1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun t => if t = i3 then 0 else (FF - 3 * eta) / 2 :=
        ⟨_, rfl⟩
      have s3 : s i3 = 0 := by simp [hs]
      have s1 : s i1 = (FF - 3 * eta) / 2 := by simp [hs, i13]
      have s2 : s i2 = (FF - 3 * eta) / 2 := by simp [hs, i23]
      refine finish eta s eta0 b1 ⟨i3, (FF - 3 * eta) / 2, fun t q => by simp [hs, q],
        by linarith, by rw [s3]⟩ ?_ (by rw [s1]; linarith) (by rw [s2]; linarith) (by rw [s3])
      rw [sum_three (f := s) i12 i13 i23, s1, s2, s3]; linarith
    have neg := not_lt.1 pos
    by_cases slack : 0 < FF - A i1 - 2 * A i2
    · -- `a_1 <= 0`, with room
      obtain ⟨eta, eta0, eta1⟩ := exists_between (show (0:ℝ) <
          min (Ex v h {h, a, c} - k0) ((FF - A i1) / 4) from
        lt_min (by linarith) (by linarith))
      have b1 := eta1.trans_le (min_le_left _ _)
      have b2 := eta1.trans_le (min_le_right _ _)
      obtain ⟨t, t0, t1⟩ := exists_between (show (0:ℝ) <
          min (eta / 2) (FF - A i1 - 2 * A i2) from lt_min (by linarith) slack)
      have c1 := t1.trans_le (min_le_left _ _)
      have c2 := t1.trans_le (min_le_right _ _)
      obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun q => if q = i1 then A i1 - eta + t
          else (FF - A i1 - 2 * eta - t) / 2 := ⟨_, rfl⟩
      have s1 : s i1 = A i1 - eta + t := by simp [hs]
      have s2 : s i2 = (FF - A i1 - 2 * eta - t) / 2 := by simp [hs, i12.symm]
      have s3 : s i3 = (FF - A i1 - 2 * eta - t) / 2 := by simp [hs, i13.symm]
      refine finish eta s eta0 b1 ⟨i1, (FF - A i1 - 2 * eta - t) / 2, fun q w => by simp [hs, w],
        by linarith, by rw [s1]; linarith⟩ ?_ (by rw [s1]; linarith) (by rw [s2]; linarith)
        (by rw [s3]; linarith)
      rw [sum_three (f := s) i12 i13 i23, s1, s2, s3]; linarith
    · -- `r = 0` and `a_2 = a_3`: `z` is on `W`
      exfalso
      apply zK
      have R : r = 0 := by linarith [not_lt.1 slack]
      have E23 : A i2 = A i3 := by linarith [not_lt.1 slack]
      have A2 : A i2 = (FF - A i1) / 2 := by linarith
      refine Or.inl ⟨hz, k0, A, k00, k0e.le, ⟨i1, (FF - A i1) / 2, fun t q => ?_, by linarith, neg⟩,
        by rw [Asum, R, hFF]; ring, by linarith, by linarith, fun i => ⟨zsi i, zp i⟩⟩
      have : ∀ a b c t : Fin 3, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
      rcases this i1 i2 i3 t i12 i13 i23 with w | w | w
      · exact absurd w q
      · rw [w]; exact A2
      · rw [w, ← E23]; exact A2
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ q
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

end W3

/-! ## Witness -/

/-- In hundredths: pairs 30, triples `012`, `013`, `023` 55 and the others 45, four-sets 70. -/
def w3n (S : Finset (Fin 5)) : ℕ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 30
  else if S.card = 3 then (if S = {0, 1, 2} ∨ S = {0, 1, 3} ∨ S = {0, 2, 3} then 55 else 45)
  else if S.card = 4 then 70 else 100

noncomputable def w3v (S : Finset (Fin 5)) : ℝ := (w3n S : ℝ) / 100

theorem w3n_bounds : ∀ S : Finset (Fin 5),
    (S.card = 1 → w3n S = 0) ∧ (S.card = 2 → w3n S = 30) ∧
    (S.card = 3 → 45 ≤ w3n S ∧ w3n S ≤ 55) ∧ (S.card = 4 → w3n S = 70) := by decide

theorem w3n_sa : ∀ S T : Finset (Fin 5), Disjoint S T → w3n S + w3n T ≤ w3n (S ∪ T) := by decide

theorem w3n_h5 : ∀ p q : Fin 5, p ≠ q →
    ∑ j ∈ Finset.univ \ {p, q}, w3n {p, q, j} ≤ 100 + 2 * w3n {p, q} := by decide

theorem w3_val (S : Finset (Fin 5)) (k : ℕ) (h : w3n S = k) : w3v S = k / 100 := by
  unfold w3v; rw [h]

theorem w3_game : Game w3v where
  univ := by rw [w3_val _ 100 (by decide)]; norm_num
  single i := by rw [w3_val _ 0 ((w3n_bounds _).1 rfl)]; norm_num
  two S h := by rw [w3_val _ 30 ((w3n_bounds S).2.1 h)]; norm_num
  three S h := by
    have q := (w3n_bounds S).2.2.1 h
    unfold w3v
    have a : (45:ℝ) ≤ w3n S := by exact_mod_cast q.1
    have b : (w3n S : ℝ) ≤ 55 := by exact_mod_cast q.2
    constructor <;> linarith
  four S h := by rw [w3_val _ 70 ((w3n_bounds S).2.2.2 h)]; norm_num
  empty := by rw [w3_val _ 0 (by decide)]; norm_num

/-- The hypotheses can hold: player `0` is of type D (all three excesses `.025`, `E = .025`). -/
theorem witnessW : Game w3v ∧ H5 w3v ∧ ThreeBad w3v 0 1 2 3 4 ∧ 0 ≤ W3.EE w3v 0 1 2 3 ∧
    Arm w3v 0 (lv w3v 0) := by
  have h5 : H5 w3v := by
    intro p q h
    have : ((∑ j ∈ Finset.univ \ {p, q}, w3n {p, q, j} : ℕ) : ℝ) ≤ 100 + 2 * w3n {p, q} := by
      exact_mod_cast w3n_h5 p q h
    rw [Nat.cast_sum] at this
    unfold Pn w3v
    rw [← Finset.sum_div]
    linarith
  have two : ∀ p q : Fin 5, p ≠ q → w3v {p, q} = 30/100 := fun p q h =>
    w3_val _ 30 ((w3n_bounds _).2.1 (Finset.card_pair h))
  have rows : Lev w3v 0 (3/40) := by
    refine ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two 0 j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le := (w3_game.three _ c).2
      rw [two 0 x hx.symm, two 0 y hy.symm]; linarith
  have l : lv w3v 0 = 3/40 := by
    refine le_antisymm (lv_le 0 _ rows) ?_
    have := arm_le_lv (v := w3v) (h := 0) (j := 1) (k := 2) (x := 3) (y := 4) (by decide)
    rw [two 0 3 (by decide), two 0 4 (by decide), w3_val {0, 1, 2} 55 (by decide)] at this
    exact le_trans (by norm_num) this
  have exv : ∀ x y : Fin 5, [(0:Fin 5), x, y].Nodup → w3n {0, x, y} = 55 →
      Ex w3v 0 {0, x, y} = 1/40 := by
    intro x y nd e
    have nd0 := nd
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at nd0
    unfold Ex
    rw [X_triple _ _ _ nd, w3_val _ 55 e, two 0 x nd0.1.1, two 0 y nd0.1.2, l]
    norm_num
  have e1 := exv 1 2 (by decide) (by decide)
  have e2 := exv 1 3 (by decide) (by decide)
  have e3 := exv 2 3 (by decide) (by decide)
  have bad : ∀ U : Finset (Fin 5), U.card = 3 → 0 ∈ U → w3n U = 45 ∨
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} := by decide
  have XU : ∀ U ∈ tri 0, Ex w3v 0 U = w3v U - 60/100 + lv w3v 0 := by
    intro U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two 0 j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  refine ⟨w3_game, h5, ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num,
    by rw [e3]; norm_num, by rw [e1, e2], by rw [e2, e3], fun U hU q => ?_⟩, ?_, ?_⟩
  · have hU' := hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU'
    rcases bad U hU'.1.2 hU'.2 with b | b
    · rw [XU U hU, w3_val U 45 b, l] at q
      norm_num at q
    · exact b
  · unfold W3.EE; rw [e1, e2, e3]; norm_num
  · intro u hu
    have four : w3v (Finset.univ.erase u) = 70/100 := by
      have : ∀ u : Fin 5, w3n (Finset.univ.erase u) = 70 := by decide
      exact w3_val _ 70 (this u)
    rw [four, two 0 u hu.symm, l]
    norm_num

#print axioms W3.props_W
#print axioms witnessW

end VNM.Tops
