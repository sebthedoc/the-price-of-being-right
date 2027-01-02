import CutG4
import TailG5

/-!
[J.5] and [J.6] for a tail player under the cuts.
-/

set_option maxHeartbeats 8000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace W3

/-- [J.5] (B1) for an uncut partner of an N or D player, below its couple value. -/
theorem nd_free (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (z : Fin 5 → ℝ) (L : lv v h ≤ z h) {i j1 j2 : Fin 3} (i1 : i ≠ j1) (i2 : i ≠ j2)
    (i12 : j1 ≠ j2) (cv : ℝ) (hcv : cv = ex v h a b c j1 + ex v h a b c j2 - De v h a b)
    (zc : z h < lv v h + cv) (zj : z h + z (P a b c i) < v {h, P a b c i})
    (C : ¬ CutP v h (P a b c i) d) :
    ∃ x ∈ W v h a b c d ∩ Cut v h, VNM.Dominates v x z := by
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
  have cle : cv ≤ Ex v h {h, a, c} := by
    have : ∀ j l : Fin 3, j ≠ l →
        ex v h a b c j + ex v h a b c l - De v h a b ≤ Ex v h {h, a, c} := by
      intro j l q
      fin_cases j <;> fin_cases l <;> simp at q <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, x0, x1, x2, dd] <;>
        linarith
    rw [hcv]; exact this j1 j2 i12
  -- the point of [21] with `rho_i = 0`; the third `s` is at an uncut partner
  obtain ⟨k, k1, k2⟩ := exists_between
    (lt_min (show z h - lv v h < cv by linarith)
      (show z h - lv v h < v {h, P a b c i} - z (P a b c i) - lv v h by linarith))
  have a1 := k2.trans_le (min_le_left _ _)
  have a2 := k2.trans_le (min_le_right _ _)
  have kk : 0 ≤ k := by linarith
  have exD : ∀ t, ex v h a b c t ≤ De v h a b := by
    intro t; fin_cases t
    exacts [e3.trans e2, e2, le_rfl]
  obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun t => if t = i then
      ex v h a b c i - De v h a b - 2 * k else
      (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 := ⟨_, rfl⟩
  have si : s i = ex v h a b c i - De v h a b - 2 * k := by simp [hs]
  have so : ∀ t, t ≠ i → s t =
      (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 := fun t q => by
    simp [hs, q]
  have tot : s 0 + s 1 + s 2 = EE v h a b c - 3 * k := by
    rw [sum_three (f := s) i1 i2 i12, si, so j1 i1.symm, so j2 i2.symm]; ring
  have half : 0 ≤ (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 := by
    have es := ex_sum v h a b c
    have s3 := sum_three (f := ex v h a b c) i1 i2 i12
    linarith
  have neg : s i ≤ 0 := by rw [si]; have := exD i; linarith
  have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * k + s t := by
    intro t
    by_cases q : t = i
    · rw [q, si]; linarith
    · rw [so t q]; have := exD t; linarith
  obtain ⟨x, mx, xh, -, xp⟩ := mkc H T k s kk (by linarith) ⟨i, _, so, half, neg⟩ tot rho
    (fun t C' => by
      have q : t ≠ i := fun e => C (e ▸ C')
      rw [so t q]; linarith)
  have xi : x (P a b c i) = v {h, P a b c i} - (lv v h + k) := by rw [xp i, si]; ring
  exact ⟨x, mx, dom_pair (hp i) (by rw [xh, xi]; linarith) (by rw [xh]; linarith)
    (by rw [xi]; linarith)⟩
end W3

namespace TL

/-- [J.2]: a couple with the pendant `hcd` is never joint. -/
theorem pendant (H : Game v) {h a b c d : Fin 5} (T : TailT v h a b c d) :
    2 * v {h, c, a} + 2 * v {h, c, d} + v {h, b} + v {c, b} - 3 * v {h, c} - 2 ≤ 0 ∧
    2 * v {h, c, b} + 2 * v {h, c, d} + v {h, a} + v {c, a} - 3 * v {h, c} - 2 ≤ 0 := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have two : ∀ i j : Fin 5, i ≠ j → 7/25 ≤ v {i, j} ∧ v {i, j} ≤ 7/20 :=
    fun i j h => H.two _ (Finset.card_pair h)
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbc : [h, b, c].Nodup := by simp [hb, hc, bc]
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h := by
    unfold Ex; rw [X_triple h a b nab]
  have Eac : Ex v h {h, a, c} = v {h, a, c} - v {h, a} - v {h, c} + lv v h := by
    unfold Ex; rw [X_triple h a c nac]
  have Ebc : Ex v h {h, b, c} = v {h, b, c} - v {h, b} - v {h, c} + lv v h := by
    unfold Ex; rw [X_triple h b c nbc]
  have Ecd := ex_cd (v := v) ncd
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have t1 := (t_bounds H nab).2
  have t4 := (t_bounds H ncd).2
  have w1 := two h a ha
  have w2 := two h b hb
  have x1 := two h c hc
  have x2 := two c a (Ne.symm ac)
  have x3 := two c b (Ne.symm bc)
  have p1 : ({h, c, a} : Finset (Fin 5)) = {h, a, c} := by rw [Finset.pair_comm]
  have p2 : ({h, c, b} : Finset (Fin 5)) = {h, b, c} := by rw [Finset.pair_comm]
  rw [p1, p2]
  constructor <;> linarith

/-- Every cut pair of a tail player is a cut pair of the triangle game. -/
theorem cutP_cut (H : Game v) {h a b c d : Fin 5} (T : TailT v h a b c d) {i j : Fin 5}
    (C : CutP v h i j) : CutP (cut v h c d) h i j := by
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
  have niu : [h, i, u].Nodup := by simp [hi, hu, iu]
  have niw : [h, i, w].Nodup := by simp [hi, hw, iw]
  -- a bad pair of partners is a pair of the triangle, or `cd`
  have bad : ∀ x y : Fin 5, [h, x, y].Nodup → 0 < Ex v h {h, x, y} →
      (({h, x, y} : Finset (Fin 5)) ≠ {h, c, d} ∧ x ≠ d ∧ y ≠ d ∧ (x = a ∨ x = b ∨ x = c) ∧
        (y = a ∨ y = b ∨ y = c)) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by
    intro x y m q
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨hx, hy⟩, xy⟩ := m0
    have xm : x ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    have ym : y ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    have mem : ∀ p q : Fin 5, ({h, x, y} : Finset (Fin 5)) = {h, p, q} →
        (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
      intro p q e
      rw [e] at xm ym
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hx, Ne.symm hy, false_or]
        at xm ym
      rcases xm with r | r <;> rcases ym with s | s
      exacts [absurd (r.trans s.symm) xy, Or.inl ⟨r, s⟩, Or.inr ⟨r, s⟩,
        absurd (r.trans s.symm) xy]
    have tri3 : ∀ p q : Fin 5, ({h, x, y} : Finset (Fin 5)) = {h, p, q} →
        (p = a ∨ p = b ∨ p = c) → (q = a ∨ q = b ∨ q = c) →
        ({h, x, y} : Finset (Fin 5)) ≠ {h, c, d} ∧ x ≠ d ∧ y ≠ d ∧ (x = a ∨ x = b ∨ x = c) ∧
          (y = a ∨ y = b ∨ y = c) := by
      intro p q e pp qq
      have nd : ∀ z : Fin 5, (z = a ∨ z = b ∨ z = c) → z ≠ d := by
        rintro z (r | r | r) <;> rw [r]
        exacts [ad, bd, cd]
      have both : (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) := by
        rcases mem p q e with ⟨r, s⟩ | ⟨r, s⟩ <;> rw [r, s]
        exacts [⟨pp, qq⟩, ⟨qq, pp⟩]
      refine ⟨fun f => ?_, nd x both.1, nd y both.2, both.1, both.2⟩
      rcases mem c d f with ⟨-, s⟩ | ⟨r, -⟩
      exacts [nd y both.2 s, nd x both.1 r]
    rcases T.only _ (tri_mem h x y m) q with o | o | o | o
    · exact Or.inl (tri3 a b o (Or.inl rfl) (Or.inr (Or.inl rfl)))
    · exact Or.inl (tri3 a c o (Or.inl rfl) (Or.inr (Or.inr rfl)))
    · exact Or.inl (tri3 b c o (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    · rcases mem c d o with r | r
      exacts [Or.inr (Or.inl r), Or.inr (Or.inr ⟨r.1, r.2⟩)]
  have P := pendant H T
  -- neither of the two bad triples of the couple is the pendant
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 nt ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hj, false_or] at m
  have nopend : ∀ u w : Fin 5, [h, i, u].Nodup → [h, i, w].Nodup → 0 < Ex v h {h, i, u} →
      0 < Ex v h {h, i, w} → u ≠ w → w ≠ j → u ≠ j → i ≠ j →
      0 < 2 * v {h, i, u} + 2 * v {h, i, w} + v {h, j} + v {i, j} - 3 * v {h, i} - 2 →
      ¬ (i = c ∧ u = d) ∧ ¬ (i = d ∧ u = c) := by
    intro u w niu niw bu bw uw wj uj ij J
    have wi : i ≠ w := by
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at niw
      exact niw.2
    refine ⟨fun ⟨ic, ud⟩ => ?_, fun ⟨id, uc⟩ => ?_⟩
    · have wd : w ≠ d := fun e => uw (ud.trans e.symm)
      have wab : w = a ∨ w = b := by
        rcases bad i w niw bw with ⟨-, -, -, -, q | q | q⟩ | ⟨-, q⟩ | ⟨q, -⟩
        exacts [Or.inl q, Or.inr q, absurd (ic.trans q.symm) wi, absurd q wd,
          absurd (ic.symm.trans q) cd]
      have jab : (w = a ∧ j = b) ∨ (w = b ∧ j = a) := by
        rcases m with q | q | q | q
        · rcases wab with r | r
          exacts [absurd (r.trans q.symm) wj, Or.inr ⟨r, q⟩]
        · rcases wab with r | r
          exacts [Or.inl ⟨r, q⟩, absurd (r.trans q.symm) wj]
        · exact absurd (ic.trans q.symm) ij
        · exact absurd (ud.trans q.symm) uj
      rcases jab with ⟨r, s⟩ | ⟨r, s⟩
      · rw [ic, ud, r, s] at J
        linarith [P.1]
      · rw [ic, ud, r, s] at J
        linarith [P.2]
    · rcases bad i w niw bw with ⟨-, q, -⟩ | ⟨q, -⟩ | ⟨-, q⟩
      · exact q id
      · exact cd (q.symm.trans id)
      · exact uw (uc.trans q.symm)
  have q1 := nopend u w niu niw bu bw uw wj uj ij J
  have q2 := nopend w u niw niu bw bu (Ne.symm uw) uj wj ij (by linarith)
  have t1 : ({h, i, u} : Finset (Fin 5)) ≠ {h, c, d} := by
    rcases bad i u niu bu with ⟨t, -⟩ | r | r
    exacts [t, absurd r q1.1, absurd r q1.2]
  have t2 : ({h, i, w} : Finset (Fin 5)) ≠ {h, c, d} := by
    rcases bad i w niw bw with ⟨t, -⟩ | r | r
    exacts [t, absurd r q2.1, absurd r q2.2]
  refine ⟨u, w, n, by rw [cut_ex H T t1]; exact bu, by rw [cut_ex H T t2]; exact bw, ?_⟩
  rw [cut_ne t1, cut_ne t2, cut_pair nt hj, cut_pair nt ij, cut_pair nt hi]
  exact J

/-- **A cut tail player.**  The only lowered threshold is at `d`, from `l_h + E_hcd` on. -/
theorem tail_cut (H : Game v) {h a b c d : Fin 5} (T : TailT v h a b c d)
    (h1 : Arm v h (lv v h))
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c})
    (K : Set (Fin 5 → ℝ)) (s1 : W3.W v h a b c d ∩ Cut v h ⊆ K)
    (s2 : N3.Low v h a b c d ⊆ K) (s3 : ZK v h a b c d ⊆ K)
    (pa : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → CutP v h (W3.P a b c i) d →
      PaP v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d K)
    (srv : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → CutP v h (W3.P a b c i) d →
      SrvP v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d K) :
    PropsT v h K (fun j t => Thr v h j t ∨ (j = d ∧ lv v h + Ex v h {h, c, d} ≤ t)) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := zdata H T h5a h5b h5c
  have D := Z.D
  have H' := cut_game H T
  have T' := cut_three H T
  have lv' := cut_lv H T
  have imp' := cut_imp (v := v) T
  have EE' : W3.EE (cut v h c d) h a b c = W3.EE v h a b c := by
    obtain ⟨e1, e2, e3⟩ := cut_exs H T
    unfold W3.EE; rw [e1, e2, e3]
  have EEneg : W3.EE v h a b c < 0 := by
    have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    have := Z.sc
    have := Z.r0
    linarith
  have lev' : ∀ t, Lev v h t → Lev (cut v h c d) h t := fun t l =>
    (lev_lv (v := cut v h c d) h).mono (lv'.symm ▸ lv_le h _ l)
  obtain ⟨hp, pd, inj, -⟩ := W3.partners n
  have exv : W3.ex (cut v h c d) h a b c = W3.ex v h a b c := by
    obtain ⟨e1, e2, e3⟩ := cut_exs H T
    unfold W3.ex; rw [e1, e2, e3]
  have Dev : W3.De (cut v h c d) h a b = Ex v h {h, a, b} := (cut_exs H T).1
  have pp : ∀ i, cut v h c d {h, W3.P a b c i} = v {h, W3.P a b c i} := fun i =>
    cut_pair n (hp i)
  have C3 : ∀ x, x ∈ Cut (cut v h c d) h → x ∈ Cut v h := by
    intro x m i j C
    have := m i j (cutP_cut H T C)
    rwa [cut_pair n C.ne.2.2] at this
  have nodP : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      [h, W3.P a b c i, W3.P a b c j, W3.P a b c l, d].Nodup := fun i j l p q r => by
    have hd' : h ≠ d := hd
    simp [hp i, hp j, hp l, hd', pd, inj.ne p, inj.ne q, inj.ne r]
  -- the couple value of the partner `i`
  have cvLe : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      Lc v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d =
        lv v h + (W3.ex v h a b c j + W3.ex v h a b c l - Ex v h {h, a, b}) ∧
      Lc (cut v h c d) h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d =
        Lc v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d ∧
      cut v h c d {h, W3.P a b c i, W3.P a b c j} = v {h, W3.P a b c i, W3.P a b c j} ∧
      cut v h c d {h, W3.P a b c i, W3.P a b c l} = v {h, W3.P a b c i, W3.P a b c l} := by
    intro i j1 j2 i1 i2 i12
    have F := W3.facts H' T'
    have nn := nodP i j1 j2 i1 i2 i12
    have nd : [h, W3.P a b c i, W3.P a b c j1].Nodup := by simp [hp i, hp j1, inj.ne i1]
    have nd' : [h, W3.P a b c i, W3.P a b c j2].Nodup := by simp [hp i, hp j2, inj.ne i2]
    have ndd : ∀ t, W3.P a b c t ≠ d := pd
    have c1 : ∀ t, t ≠ i → cut v h c d {h, W3.P a b c i, W3.P a b c t} =
        v {h, W3.P a b c i, W3.P a b c t} := by
      intro t ti
      refine cut_ne (fun e => ?_)
      have di : d ∈ ({h, W3.P a b c i, W3.P a b c t} : Finset (Fin 5)) := by rw [e]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at di
      rcases di with r | r | r
      exacts [hd r.symm, ndd i r.symm, ndd t r.symm]
    have e1 := c1 j1 i1.symm
    have e2 := c1 j2 i2.symm
    have L2 : Lc (cut v h c d) h (W3.P a b c i) (W3.P a b c j1) (W3.P a b c j2) d =
        Lc v h (W3.P a b c i) (W3.P a b c j1) (W3.P a b c j2) d := by
      unfold Lc
      rw [e1, e2, cut_pair n hd, cut_pair n (hp i)]
    refine ⟨?_, L2, e1, e2⟩
    rw [← L2, ← lv', ← exv, ← Dev]
    have Tj := W3.ex_tri (v := cut v h c d) (h := h) (a := a) (b := b) (c := c) (i := j2) (j := i)
      (k := j1) i2.symm i12.symm i1
    have Tl := W3.ex_tri (v := cut v h c d) (h := h) (a := a) (b := b) (c := c) (i := j1) (j := i)
      (k := j2) i1.symm i12 i2
    have Tj' := Tj
    have Tl' := Tl
    unfold Ex at Tj' Tl'
    rw [X_triple _ _ _ nd] at Tj'
    rw [X_triple _ _ _ nd'] at Tl'
    have sv3 : cut v h c d {h, W3.P a b c i} + cut v h c d {h, W3.P a b c j1} +
        cut v h c d {h, W3.P a b c j2} =
        cut v h c d {h, a} + cut v h c d {h, b} + cut v h c d {h, c} :=
      (W3.sum_three (f := fun i => cut v h c d {h, W3.P a b c i}) i1 i2 i12).symm.trans
        (show cut v h c d {h, W3.P a b c 0} + cut v h c d {h, W3.P a b c 1} +
          cut v h c d {h, W3.P a b c 2} =
          cut v h c d {h, a} + cut v h c d {h, b} + cut v h c d {h, c} from rfl)
    have f3 := F.f3
    have dD := F.dD
    have g2 := F.g2
    have dd : W3.De (cut v h c d) h a b = Ex (cut v h c d) h {h, a, b} := rfl
    unfold Lc
    linarith
  -- [J.3]: the two-bad points of the triangle satisfy all cuts
  have tbT : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → ∀ x,
      TB v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d x →
      (x h + x (W3.P a b c i) = v {h, W3.P a b c i} ∨
        W3.EE v h a b c ≤ 3 * (x h - lv v h)) → x ∈ K := by
    intro i j l p q r x t side
    obtain ⟨-, L2, e1, e2⟩ := cvLe i j l p q r
    have t' : TB (cut v h c d) h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d x := by
      refine ⟨imp'.symm ▸ t.imp, by rw [lv']; exact t.k0, by rw [pp]; exact t.al0,
        by rw [L2, pp]; exact t.mu0, by rw [cut_pair n hd]; exact t.pw,
        by rw [cut_pair n (pd i)]; exact t.qw, by rw [e1, e2]; exact t.bc⟩
    have m := W3.tbW H' T' p q r t' (by rw [pp, EE', lv']; exact side)
    rw [cut_W H T] at m
    exact s1 ⟨m.1, C3 x m.2⟩
  have sub : ∀ z : Fin 5 → ℝ, (∃ x ∈ K, VNM.Dominates v x z) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
  have zfin : ∀ (z x : Fin 5 → ℝ), x ∈ ZK v h a b c d → VNM.Dominates v x z →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z x xm q => ⟨x, Or.inl (s3 xm), q⟩
  refine ⟨fun z hz zK _ nl => ?_, fun j jh z hz zK _ zj lz lj nt => ?_,
    fun S Sc hS z hz zK _ P2 lz _ ns => ?_, ?_⟩
  · -- (L)
    obtain ⟨x, xm, q⟩ := N3.lowerT H' T' (by rw [EE']; exact EEneg) (N3.Low v h a b c d)
      (by rw [cut_Low H T]) z (imp'.symm ▸ hz) (by rw [cut_Low H T]; exact fun m => zK (s2 m))
      (fun l => nl ((lev_lv h).mono (lv' ▸ lv_le h _ l)))
    exact ⟨x, Or.inl (s2 xm), cut_dom T q⟩
  · -- (B1)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have m' : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    have nt1 : ¬ Thr v h j (z h) := fun a' => nt (Or.inl a')
    -- below its couple value a partner of the triangle is served by points with all the cuts
    have low : ∀ i j1 j2 : Fin 3, i ≠ j1 → i ≠ j2 → j1 ≠ j2 → j = W3.P a b c i →
        z h < lv v h + (W3.ex v h a b c j1 + W3.ex v h a b c j2 - Ex v h {h, a, b}) →
        ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro i j1 j2 i1 i2 i12 ji zc
      rw [ji] at zj lj
      have nod := nodP i j1 j2 i1 i2 i12
      obtain ⟨Le, -, -, -⟩ := cvLe i j1 j2 i1 i2 i12
      by_cases C : CutP v h (W3.P a b c i) d
      · have J := W3.nd_J T' i1 i2 i12 (cutP_cut H T C)
        obtain ⟨-, -, e1, e2⟩ := cvLe i j1 j2 i1 i2 i12
        rw [e1, e2, cut_pair n hd, cut_pair n (pd i), pp] at J
        refine sub z (pair_pts H nod J z L (lv_le _ _ lj) (by rw [Le]; exact zc) zj K
          (fun y ly yL yw _ => ?_) (pa i j1 j2 i1 i2 i12 C))
        obtain ⟨x, t, q1, q2⟩ := tb_pt H nod y ly yL yw
        exact ⟨x, tbT i j1 j2 i1 i2 i12 x t (Or.inl (by rw [q1, q2]; ring)), q1, q2⟩
      have C' : ¬ CutP (cut v h c d) h (W3.P a b c i) d := by
        rintro ⟨u, w, nn, bu, bw, J⟩
        refine C ?_
        have nn0 := nn
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nn0
        obtain ⟨⟨hi, hu, hw, -⟩, ⟨iu, iw, -⟩, -⟩ := nn0
        have nc : ∀ y : Fin 5, 0 < Ex (cut v h c d) h {h, W3.P a b c i, y} →
            ({h, W3.P a b c i, y} : Finset (Fin 5)) ≠ {h, c, d} := fun y q e => by
          rw [e, cut_ex_cd H T] at q; exact lt_irrefl _ q
        have t1 := nc u bu
        have t2 := nc w bw
        refine ⟨u, w, nn, by rwa [cut_ex H T t1] at bu, by rwa [cut_ex H T t2] at bw, ?_⟩
        rwa [cut_ne t1, cut_ne t2, cut_pair n hd, cut_pair n (pd i), pp] at J
      obtain ⟨x, xm, dm⟩ := W3.nd_free H' T' z (by rw [lv']; exact L) i1 i2 i12 _ rfl
        (by rw [lv', exv, Dev]; exact zc) (by rw [pp]; exact zj) C'
      rw [cut_W H T] at xm
      exact sub z ⟨x, s1 ⟨xm.1, C3 x xm.2⟩, cut_dom T dm⟩
    have thr : (j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) →
        (j = b → lv v h + Ex v h {h, b, c} ≤ z h) →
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
      have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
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
      have C2 : Couple h j {h, a, b} {h, b, c} →
          Ex v h {h, a, b} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
        rintro ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · have x1 : b ∈ ({h, a, b} : Finset (Fin 5)).erase h := by simp [Ne.symm hb]
          have x2 : b ∈ ({h, b, c} : Finset (Fin 5)).erase h := by simp [Ne.symm hb]
          exact absurd x2 (Finset.disjoint_left.1 c' x1)
        · have : j = b := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or] at m1 m2
            rcases m1 with r | r
            · rcases m2 with r' | r'
              · exact r'
              exact absurd (r.symm.trans r') ac
            · exact r
          linarith [cb this]
        · have : j = d := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or, not_or] at m1 m2
            rcases m' with r | r | r | r
            · exact absurd r m1.1
            · exact absurd r m1.2
            · exact absurd r m2.2
            · exact r
          linarith [ca (Or.inr this)]
      have C3 : Ex v h {h, a, c} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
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
    have X1 := Z.X1
    have bac := T.bac
    have bbc := T.bbc
    have bcd := T.bcd
    have le1 := T.le1
    have le2 := T.le2
    have lecd := T.lecd
    have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    have x0 : W3.ex v h a b c 0 = Ex v h {h, b, c} := rfl
    have x1 : W3.ex v h a b c 1 = Ex v h {h, a, c} := rfl
    have x2 : W3.ex v h a b c 2 = Ex v h {h, a, b} := rfl
    rcases m' with r | r | r | r
    · by_cases zc : z h < lv v h + Ex v h {h, a, c}
      · exact low 0 1 2 (by decide) (by decide) (by decide) r (by rw [x1, x2]; linarith)
      have ca := not_lt.1 zc
      by_cases zr : z h < lv v h + Ex v h {h, c, d}
      · obtain ⟨y, y1, y3, y4⟩ := pick zr
        obtain ⟨x, xm, e1, e2, -⟩ := mem_Z H Z (y - lv v h) 0 (y - lv v h + Ex v h {h, a, c})
          (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith)
        exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
      refine (nt1 (thr (fun _ => ca) (fun q => ?_) (not_lt.1 zr))).elim
      exact absurd (r.symm.trans q) ab
    · by_cases zc : z h < lv v h + Ex v h {h, b, c}
      · exact low 1 0 2 (by decide) (by decide) (by decide) r (by rw [x0, x2]; linarith)
      have cb := not_lt.1 zc
      by_cases zr : z h < lv v h + Ex v h {h, c, d}
      · obtain ⟨y, y1, y3, y4⟩ := pick zr
        obtain ⟨x, xm, e1, -, e3, -⟩ := mem_Z H Z (y - lv v h)
          (Ex v h {h, a, b} + (y - lv v h)) (y - lv v h + Ex v h {h, b, c})
          (by linarith) (by linarith) (by linarith) le_rfl
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
      refine (nt1 (thr (fun q => ?_) (fun _ => cb) (not_lt.1 zr))).elim
      rcases q with q | q
      · exact absurd (q.symm.trans r) ab
      · exact absurd (r.symm.trans q) bd
    · by_cases zr : z h < lv v h + Ex v h {h, c, d}
      · obtain ⟨y, y1, y3, y4⟩ := pick zr
        obtain ⟨mx, hmx⟩ : ∃ w, w = max 0 (y - lv v h + Ex v h {h, a, c}) := ⟨_, rfl⟩
        have mx0 : 0 ≤ mx := hmx ▸ le_max_left _ _
        have mx1 : y - lv v h + Ex v h {h, a, c} ≤ mx := hmx ▸ le_max_right _ _
        have mx2 : mx ≤ Ex v h {h, a, b} - Ex v h {h, b, c} := by
          rw [hmx]; exact max_le (by linarith) (by linarith)
        have mx3 : mx ≤ Ex v h {h, a, b} + (y - lv v h) := by linarith
        have Ead := Z.adD
        obtain ⟨x, xm, e1, -, -, e4, -⟩ := mem_Z H Z (y - lv v h) mx 0
          (by linarith) (by linarith) mx0 mx3 le_rfl (by linarith)
          (by linarith) (by
            have : Ex v h {h, a, d} ≤ 0 := by linarith
            linarith) (by linarith) (by
            have : Ex v h {h, b, d} ≤ 0 := by linarith
            linarith)
        exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
      refine (nt1 (thr (fun q => ?_) (fun q => ?_) (not_lt.1 zr))).elim
      · rcases q with q | q
        · exact absurd (q.symm.trans r) ac
        · exact absurd (r.symm.trans q) cd
      · exact absurd (q.symm.trans r) bc
    · have zr : z h < lv v h + Ex v h {h, c, d} := not_le.1 fun q => nt (Or.inr ⟨r, q⟩)
      obtain ⟨y, y1, y3, y4⟩ := pick zr
      have Ead : Ex v h {h, a, d} ≤ 0 := by linarith
      have Ebd : Ex v h {h, b, d} ≤ 0 := by linarith
      have adD := Z.adD
      obtain ⟨mx, hmx⟩ : ∃ w, w = max (max 0 (y - lv v h + Ex v h {h, a, d}))
          (Ex v h {h, a, c} - (y - lv v h)) := ⟨_, rfl⟩
      have mx0 : 0 ≤ mx := hmx ▸ (le_max_left _ _).trans (le_max_left _ _)
      have mx1 : y - lv v h + Ex v h {h, a, d} ≤ mx :=
        hmx ▸ (le_max_right _ _).trans (le_max_left _ _)
      have mx4 : Ex v h {h, a, c} - (y - lv v h) ≤ mx := hmx ▸ le_max_right _ _
      have mx2 : mx ≤ Ex v h {h, a, b} + (y - lv v h) := by
        rw [hmx]; exact max_le (max_le (by linarith) (by linarith)) (by linarith)
      have mx5 : mx ≤ Ex v h {h, a, b} - Ex v h {h, b, d} := by
        rw [hmx]; exact max_le (max_le (by linarith) (by linarith)) (by linarith)
      have mx6 : mx ≤ Ex v h {h, a, b} - Ex v h {h, b, c} + 2 * (y - lv v h) := by
        rw [hmx]; exact max_le (max_le (by linarith) (by linarith)) (by linarith)
      obtain ⟨x, xm, e1, -, -, -, e5⟩ := mem_Z H Z (y - lv v h) mx (2 * (y - lv v h))
        (by linarith) (by linarith) mx0 mx2 (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
  · -- (B2)
    have L := lv_le h _ (lz h)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have P2' : ∀ p q : Fin 5, p ≠ q → cut v h c d {p, q} ≤ z p + z q := fun p q pq => by
      rw [cut_pair n pq]; exact P2 p q pq
    by_cases uns : ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        z h - lv v h + (z h + z (W3.P a b c i) - v {h, W3.P a b c i}) <
          W3.ex v h a b c j + W3.ex v h a b c l - Ex v h {h, a, b}
    · refine sub z ?_
      -- an unsafe partner whose couple is joint is served first
      have joint : (∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ CutP v h (W3.P a b c i) d ∧
          z h - lv v h + (z h + z (W3.P a b c i) - v {h, W3.P a b c i}) <
            W3.ex v h a b c j + W3.ex v h a b c l - Ex v h {h, a, b}) →
          ∃ x ∈ K, VNM.Dominates v x z := by
        rintro ⟨i, j, l, ij, il, jl, C, u⟩
        have nod := nodP i j l ij il jl
        obtain ⟨Le, -, -, -⟩ := cvLe i j l ij il jl
        have U0 : 0 < Lc v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d - z h -
            (z h + z (W3.P a b c i) - v {h, W3.P a b c i}) := by rw [Le]; linarith
        by_cases side : v {W3.P a b c i, d} - z (W3.P a b c i) ≤ v {h, d} - z h
        · exact joint_case_ge H nod z hz P2 L U0 side K
            (fun x t xz => tbT i j l ij il jl x t (Or.inr (by linarith))) zK
        refine srv i j l ij il jl C z hz P2 (lv_le _ _ (lz _)) ?_ (not_le.1 side) zK
        have La' : Lc v (W3.P a b c i) h (W3.P a b c j) (W3.P a b c l) d =
            Lc v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d - v {h, d} +
              v {W3.P a b c i, d} := by
          have c1 : ∀ x : Fin 5, ({W3.P a b c i, h, x} : Finset (Fin 5)) =
              {h, W3.P a b c i, x} := fun x => Finset.insert_comm _ h {x}
          unfold Lc; rw [c1, c1, Finset.pair_comm (W3.P a b c i) h]; ring
        rw [La', Finset.pair_comm (W3.P a b c i) h]; linarith [not_le.1 side]
      by_cases J : ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ CutP v h (W3.P a b c i) d ∧
          z h - lv v h + (z h + z (W3.P a b c i) - v {h, W3.P a b c i}) <
            W3.ex v h a b c j + W3.ex v h a b c l - Ex v h {h, a, b}
      · exact joint J
      obtain ⟨i, j, l, ij, il, jl, u⟩ := uns
      have s1' : W3.W (cut v h c d) h a b c d ∩ Cut (cut v h c d) h ⊆ K := fun x m => by
        rw [cut_W H T] at m
        exact s1 ⟨m.1, C3 x m.2⟩
      obtain ⟨x, xm, dm⟩ := W3.nd_unsafe H' T' z (imp'.symm ▸ hz) P2' (by rw [lv']; exact L) K
        s1' zK i j l ij il jl (by rw [lv', exv, Dev, pp]; exact u) (fun C U0 more => by
          refine (J ⟨i, j, l, ij, il, jl, ?_, u⟩).elim
          obtain ⟨u', w', nn, bu, bw, J'⟩ := C
          have nn0 := nn
          simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
            not_false_eq_true, and_true] at nn0
          have nc : ∀ y : Fin 5, 0 < Ex (cut v h c d) h {h, W3.P a b c i, y} →
              ({h, W3.P a b c i, y} : Finset (Fin 5)) ≠ {h, c, d} := fun y q e => by
            rw [e, cut_ex_cd H T] at q; exact lt_irrefl _ q
          have t1 := nc u' bu
          have t2 := nc w' bw
          refine ⟨u', w', nn, by rwa [cut_ex H T t1] at bu, by rwa [cut_ex H T t2] at bw, ?_⟩
          rwa [cut_ne t1, cut_ne t2, cut_pair n hd, cut_pair n (pd i), pp] at J')
      exact ⟨x, xm, cut_dom T dm⟩
    have safe3 : ∀ (i j l : Fin 3), i ≠ j → i ≠ l → j ≠ l →
        W3.ex v h a b c j + W3.ex v h a b c l - Ex v h {h, a, b} ≤
          z h - lv v h + (z h + z (W3.P a b c i) - v {h, W3.P a b c i}) :=
      fun i j l p q r => not_lt.1 fun s => uns ⟨i, j, l, p, q, r, s⟩
    have s0 : ∀ j, h ≠ j → 0 ≤ z h + z j - v {h, j} := fun j hj => by
      have := P2 h j hj; linarith
    have sa0 := s0 a ha
    have sb0 := s0 b hb
    have Ead : Ex v h {h, a, d} ≤ 0 := by
      have := Z.sa; have := T.bac; linarith
    have Ebd : Ex v h {h, b, d} ≤ 0 := by
      have := Z.sb; have := T.bbc; linarith
    by_cases zr : z h < lv v h + Ex v h {h, c, d}
    · have lac : Ex v h {h, a, c} + Ex v h {h, a, b} - Ex v h {h, a, b} ≤
          z h - lv v h + (z h + z a - v {h, a}) :=
        safe3 0 1 2 (by decide) (by decide) (by decide)
      have lbc : Ex v h {h, b, c} + Ex v h {h, a, b} - Ex v h {h, a, b} ≤
          z h - lv v h + (z h + z b - v {h, b}) :=
        safe3 1 0 2 (by decide) (by decide) (by decide)
      obtain ⟨x, xm, xd⟩ := Z_upper H Z z hz (fun q => zK (s3 q)) L zr (P2 h a ha)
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
          + (z h + z a - v {h, a}) := by
        have : Ex v h {h, a, c} + Ex v h {h, a, b} - Ex v h {h, a, b} ≤
            z h - lv v h + (z h + z a - v {h, a}) :=
          safe3 0 1 2 (by decide) (by decide) (by decide)
        linarith
      have c2 : Ex v h {h, a, b} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} + (z h - lv v h)
          + (z h + z b - v {h, b}) := by
        have : Ex v h {h, b, c} + Ex v h {h, a, b} - Ex v h {h, a, b} ≤
            z h - lv v h + (z h + z b - v {h, b}) :=
          safe3 1 0 2 (by decide) (by decide) (by decide)
        linarith
      have c3 : Ex v h {h, a, c} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} + (z h - lv v h)
          + (z h + z c - v {h, c}) := by
        have : Ex v h {h, b, c} + Ex v h {h, a, c} - Ex v h {h, a, b} ≤
            z h - lv v h + (z h + z c - v {h, c}) :=
          safe3 2 0 1 (by decide) (by decide) (by decide)
        linarith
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
        | (refine Or.inr ⟨c, Ne.symm hc, ?_, ?_, ?_⟩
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

/-- The core serves the pair with `d` from `l_h + E_hcd` on. -/
theorem tail_pd (H : Game v) {h a b c d : Fin 5} (T : TailT v h a b c d)
    (h1 : Arm v h (lv v h))
    (z : Fin 5 → ℝ) (lz : Lev v h (z h)) (big : lv v h + Ex v h {h, c, d} ≤ z h)
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c})
    (hd : Thr v d h (z d)) (hlt : z h + z d < v {h, d}) (hP : Pn v h d ≤ v {h, d}) :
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
  have L := lv_le h _ lz
  have D := (tnums H T).D
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [_root_.VNM.Tops.tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
  have only_d : ∀ U : Finset (Fin 5), U.card = 3 → h ∈ U → d ∈ U → 0 < Ex v h U →
      U = {h, c, d} := by
    intro U cU mU dU bU
    rcases T.only U (mem U cU mU) bU with r | r | r | r
    · rw [r] at dU
      simp [Ne.symm hd', Ne.symm ad, Ne.symm bd] at dU
    · rw [r] at dU
      simp [Ne.symm hd', Ne.symm ad, Ne.symm cd] at dU
    · rw [r] at dU
      simp [Ne.symm hd', Ne.symm bd, Ne.symm cd] at dU
    · exact r
  have max : ∀ U : Finset (Fin 5), U.card = 3 → h ∈ U → 0 < Ex v h U →
      Ex v h U ≤ Ex v h {h, a, b} := by
    intro U cU mU bU
    rcases T.only U (mem U cU mU) bU with r | r | r | r <;> rw [r]
    · exact le1
    · exact le2.trans le1
    · exact lecd
  have nod : [h, d, a, b, c].Nodup := by
    simp [hd', ha, hb, hc, Ne.symm ad, Ne.symm bd, Ne.symm cd, ab, ac, bc]
  refine lemmaPj3 H z (p := h) (w := d) (q := a) (b := b) (c := c) nod lz (h1.mono L)
    (fun U U' cU mU cU' mU' cp side => ?_) ?_ hd hlt hP
  · by_cases bU : 0 < Ex v h U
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
    rcases side with q | q
    · have r := only_d U cU mU q bU
      have := max U' cU' mU' bU'
      rw [r]; linarith
    · have r := only_d U' cU' mU' q bU'
      have := max U cU mU bU
      rw [r]; linarith
  · have x1 := X_triple (v := v) h a b (show [h, a, b].Nodup by simp [ha, hb, ab])
    have x2 := X_triple (v := v) h a c (show [h, a, c].Nodup by simp [ha, hc, ac])
    have x3 := X_triple (v := v) h b c (show [h, b, c].Nodup by simp [hb, hc, bc])
    have f := three_f (v := v) n
    have Z1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b} := le1
    have Z2 : Ex v h {h, b, c} ≤ Ex v h {h, a, b} := le2.trans le1
    have Z := zdata H T h5a h5b h5c
    have sc := Z.sc
    have r0 := Z.r0
    unfold Ex at D Z1 Z2 big bcd sc r0
    linarith

#print axioms tail_cut
#print axioms tail_pd

end TL

end VNM.Tops
