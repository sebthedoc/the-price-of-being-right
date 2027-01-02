import H5Ext
/-! Lemma O and Lemma T of H5-INTERNAL-BY-HAND for every `IsPieces` set. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- `x_h <= .17`, and `.11 <= x_j`, `x(hj) <= .44` for the four partners. -/
def Good (h a b c d : Fin 5) (x : Fin 5 → ℝ) : Prop :=
  x h ≤ 17/100 ∧ (11/100 ≤ x a ∧ x h + x a ≤ 11/25) ∧ (11/100 ≤ x b ∧ x h + x b ≤ 11/25) ∧
    (11/100 ≤ x c ∧ x h + x c ≤ 11/25) ∧ (11/100 ≤ x d ∧ x h + x d ≤ 11/25)

/-- Region numbers at the owner `h`. -/
structure Reg (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  wa : 7/25 ≤ v {h, a} ∧ v {h, a} ≤ 7/20
  wb : 7/25 ≤ v {h, b} ∧ v {h, b} ≤ 7/20
  wc : 7/25 ≤ v {h, c} ∧ v {h, c} ≤ 7/20
  wd : 7/25 ≤ v {h, d} ∧ v {h, d} ≤ 7/20
  ab : 9/20 ≤ v {h, a, b} ∧ v {h, a, b} ≤ 11/20
  ac : 9/20 ≤ v {h, a, c} ∧ v {h, a, c} ≤ 11/20
  ad : 9/20 ≤ v {h, a, d} ∧ v {h, a, d} ≤ 11/20
  bc : 9/20 ≤ v {h, b, c} ∧ v {h, b, c} ≤ 11/20
  bd : 9/20 ≤ v {h, b, d} ∧ v {h, b, d} ≤ 11/20
  cd : 9/20 ≤ v {h, c, d} ∧ v {h, c, d} ≤ 11/20
  Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h
  Eac : Ex v h {h, a, c} = v {h, a, c} - v {h, a} - v {h, c} + lv v h
  Ead : Ex v h {h, a, d} = v {h, a, d} - v {h, a} - v {h, d} + lv v h
  Ebc : Ex v h {h, b, c} = v {h, b, c} - v {h, b} - v {h, c} + lv v h
  Ebd : Ex v h {h, b, d} = v {h, b, d} - v {h, b} - v {h, d} + lv v h
  Ecd : Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h
  g1 : lv v h ≤ 2/15
  f3 : 3 * fv v h = v {h, a} + v {h, b} + v {h, c} + v {h, d} - 1
  fg : fv v h ≤ lv v h
  sab : (v {h, a} + v {h, b} + v {h, c, d} - 1) / 2 ≤ lv v h
  sac : (v {h, a} + v {h, c} + v {h, b, d} - 1) / 2 ≤ lv v h
  sad : (v {h, a} + v {h, d} + v {h, b, c} - 1) / 2 ≤ lv v h
  sbc : (v {h, b} + v {h, c} + v {h, a, d} - 1) / 2 ≤ lv v h
  sbd : (v {h, b} + v {h, d} + v {h, a, c} - 1) / 2 ≤ lv v h
  scd : (v {h, c} + v {h, d} + v {h, a, b} - 1) / 2 ≤ lv v h

theorem reg (H : Game v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) : Reg v h a b c d := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have two : ∀ p q : Fin 5, p ≠ q → 7/25 ≤ v {p, q} ∧ v {p, q} ≤ 7/20 :=
    fun p q e => H.two _ (Finset.card_pair e)
  have three : ∀ p q r : Fin 5, p ≠ q → p ≠ r → q ≠ r →
      9/20 ≤ v {p, q, r} ∧ v {p, q, r} ≤ 11/20 := fun p q r e f g => H.three _ (by
    rw [Finset.card_insert_of_notMem (by simp [e, f]), Finset.card_pair g])
  have E : ∀ p q : Fin 5, h ≠ p → h ≠ q → p ≠ q →
      Ex v h {h, p, q} = v {h, p, q} - v {h, p} - v {h, q} + lv v h := by
    intro p q e f g
    unfold Ex; rw [X_triple h p q (by simp [e, f, g])]
  have key : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup →
      [h, c, d, a, b].Nodup ∧ [h, b, d, a, c].Nodup ∧ [h, b, c, a, d].Nodup ∧
      [h, a, d, b, c].Nodup ∧ [h, a, c, b, d].Nodup := by decide +kernel
  obtain ⟨k1, k2, k3, k4, k5⟩ := key h a b c d n
  exact ⟨two _ _ ha, two _ _ hb, two _ _ hc, two _ _ hd, three _ _ _ ha hb ab,
    three _ _ _ ha hc ac, three _ _ _ ha hd ad, three _ _ _ hb hc bc, three _ _ _ hb hd bd,
    three _ _ _ hc hd cd, E a b ha hb ab, E a c ha hc ac, E a d ha hd ad, E b c hb hc bc,
    E b d hb hd bd, E c d hc hd cd, lv_small H h, three_f n, lv_nonneg_delta n,
    arm_le_lv k1, arm_le_lv k2, arm_le_lv k3, arm_le_lv k4, arm_le_lv k5, arm_le_lv n⟩

/-- With `hab` bad and of the largest excess, `2 g = v(hab) + w_c + w_d - 1`. -/
theorem lv_worst (H : Game v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup)
    (bad : 0 < Ex v h {h, a, b})
    (mx : ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b}) :
    2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1 := by
  have R := reg H n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have m : ∀ p q : Fin 5, h ≠ p → h ≠ q → p ≠ q → Ex v h {h, p, q} ≤ Ex v h {h, a, b} :=
    fun p q e f g => mx _ (tri_mem h p q (by simp [e, f, g]))
  have m1 := m a c ha hc ac
  have m2 := m a d ha hd ad
  have m3 := m b c hb hc bc
  have m4 := m b d hb hd bd
  have m5 := m c d hc hd cd
  have le : lv v h ≤ max (fv v h) ((v {h, a, b} + v {h, c} + v {h, d} - 1) / 2) := by
    refine lv_le h _ ⟨le_max_left _ _, fun p q hp hq pq => ?_⟩
    have ex1 : ∀ h p q : Fin 5, p ≠ h → q ≠ h → p ≠ q → ∃ r s, [h, r, s, p, q].Nodup := by
      decide +kernel
    have ex2 : ∀ h r s p q : Fin 5, [h, r, s, p, q].Nodup →
        (Finset.univ \ {p, q} : Finset (Fin 5)) = {h, r, s} := by decide +kernel
    obtain ⟨r, s, n'⟩ := ex1 h p q hp hq pq
    rw [ex2 h r s p q n']
    refine le_trans ?_ (le_max_right _ _)
    have f := three_f (v := v) n'
    have f' := three_f (v := v) n
    have n3 : [h, r, s].Nodup := n'.sublist (by
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.nil_sublist _))))
    have e := mx _ (tri_mem h r s n3)
    have es : Ex v h {h, r, s} = v {h, r, s} - v {h, r} - v {h, s} + lv v h := by
      unfold Ex; rw [X_triple h r s n3]
    have := R.Eab
    linarith
  have lo := R.scd
  rcases le_total (fv v h) ((v {h, a, b} + v {h, c} + v {h, d} - 1) / 2) with o | o
  · rw [max_eq_right o] at le
    linarith
  · rw [max_eq_left o] at le
    have := R.fg
    have := R.f3
    have := R.Eab
    linarith

/-- The same for all partners, without names. -/
def Goodu (h : Fin 5) (x : Fin 5 → ℝ) : Prop :=
  x h ≤ 17/100 ∧ ∀ j, j ≠ h → 11/100 ≤ x j ∧ x h + x j ≤ 11/25

theorem Good.u {h a b c d : Fin 5} {x : Fin 5 → ℝ} (n : [h, a, b, c, d].Nodup)
    (g : Good h a b c d x) : Goodu h x := by
  refine ⟨g.1, fun j hj => ?_⟩
  have : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hj
  exacts [g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2]

macro "good" : tactic =>
  `(tactic| (refine ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩))

/-- Brings the region numbers and the total of an imputation into the context. -/
macro "setup" H:ident n:ident xi:term : tactic =>
  `(tactic| (
    have R := reg $H $n
    obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
      ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
      sad, sbc, sbd, scd⟩ := R
    have tot := (sum5 _ $n).symm.trans (($xi).1.trans (($H).univ))))

set_option maxHeartbeats 4000000

variable {h a b c d : Fin 5} {x : Fin 5 → ℝ}

theorem ot_arm (H : Game v) (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (hx : x ∈ ArmA v h a b c d) : Good h a b c d x := by
  obtain ⟨xi, e1, e2, e3, hc⟩ := hx
  setup H n xi
  rcases hc with ⟨p, q, r, s⟩ | ⟨p, q, r⟩ <;> good

theorem ot_z (H : Game v) (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (le : Ex v h {h, c, d} ≤ Ex v h {h, a, b})
    (hx : x ∈ ZK v h a b c d) : Good h a b c d x := by
  obtain ⟨xi, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hx
  setup H n xi
  good

theorem ot_zp (H : Game v) {p i j k : Fin 5} (n : [h, p, i, j, k].Nodup)
    (hx : x ∈ Zp v h p) : Goodu h x := by
  apply Good.u n
  obtain ⟨xi, p1, p2, p3, p4, p5⟩ := hx
  have key : ∀ h p i j k : Fin 5, [h, p, i, j, k].Nodup →
      [h, p, i, j].Nodup ∧ [h, p, i, k].Nodup ∧ [h, p, j, k].Nodup := by decide +kernel
  obtain ⟨m1, m2, m3⟩ := key h p i j k n
  have t1 := p5 i j m1
  have t2 := p5 i k m2
  have t3 := p5 j k m3
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hp, hi, hj, hk⟩, -⟩ := n0
  have u1 := p4 i hi
  have u2 := p4 j hj
  have u3 := p4 k hk
  have f : v (Finset.univ.erase p) ≤ 18/25 :=
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  setup H n xi
  good

theorem ot_seg (H : Game v) {s : Fin 5} (hs : h ≠ s) (g : ∀ U ∈ tri h, Ex v h U ≤ 0)
    (hx : x ∈ Seg' v h s) : Goodu h x := by
  obtain ⟨xi, p1, p2⟩ := hx
  have key : ∀ h s : Fin 5, h ≠ s → ∃ a b c : Fin 5, [h, s, a, b, c].Nodup := by decide +kernel
  obtain ⟨a, b, c, n⟩ := key h s hs
  apply Good.u n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, ha, hb, hc⟩, ⟨sa, sb, sc⟩, -⟩ := n0
  have u1 := p2 a (Ne.symm ha) (Ne.symm sa)
  have u2 := p2 b (Ne.symm hb) (Ne.symm sb)
  have u3 := p2 c (Ne.symm hc) (Ne.symm sc)
  have l := lv_of_good g
  have x0 := xi.2 h
  rw [H.single] at x0
  setup H n xi
  good

section two
variable (H : Game v) (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (e0 : 0 < Ex v h {h, a, c}) (le : Ex v h {h, a, c} ≤ Ex v h {h, a, b})
include H n g2 e0 le

theorem ot_k2 (hx : x ∈ K2 v h a b c d) : Good h a b c d x := by
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · obtain ⟨xi, k, al, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hx
    setup H n xi
    good
  · obtain ⟨xi, p1, p2, p3, p4, p5, p6, p7⟩ := hx
    setup H n xi
    have x0 := xi.2 h
    rw [H.single] at x0
    unfold k1 lam at *
    good
  · obtain ⟨xi, p1, p2, p3, p4, p5, p6⟩ := hx
    setup H n xi
    unfold k1 lam at *
    good
  · obtain ⟨xi, p1, p2, p3, p4, p5, p6⟩ := hx
    setup H n xi
    unfold ks k1 lam at *
    good
  · obtain ⟨xi, p1, p2, p3, p4, p5⟩ := hx
    setup H n xi
    unfold ks k1 lam at *
    good
end two

section tri
variable (H : Game v) (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (e0 : 0 < Ex v h {h, b, c}) (le1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b})
    (le2 : Ex v h {h, b, c} ≤ Ex v h {h, a, c})
include H n g2 e0 le1 le2

theorem ot_w (hx : x ∈ W3.W v h a b c d) : Good h a b c d x := by
  obtain ⟨xi, k, s, k0, ke, ⟨t, mu, sm, mu0, st⟩, ssum, xh, xd, hh⟩ := hx
  obtain ⟨q0, r0⟩ := hh 0
  obtain ⟨q1, r1⟩ := hh 1
  obtain ⟨q2, r2⟩ := hh 2
  simp [W3.P, W3.ex, W3.De] at q0 r0 q1 r1 q2 r2
  unfold W3.EE at ssum
  setup H n xi
  fin_cases t
  · have u := sm 1 (by decide)
    have w := sm 2 (by decide)
    simp at st
    good
  · have u := sm 0 (by decide)
    have w := sm 2 (by decide)
    simp at st
    good
  · have u := sm 0 (by decide)
    have w := sm 1 (by decide)
    simp at st
    good

theorem ot_dlow (hE : 0 ≤ W3.EE v h a b c) (hx : x ∈ D3.Low v h a b c d) : Good h a b c d x := by
  obtain ⟨xi, m, sp, sq, sr, mg, ⟨m0, I⟩, p1, p2, p3, p4, p5⟩ := hx
  unfold W3.EE at *
  setup H n xi
  rcases I with I | I | I | I | I | I | I | I | I | I | I <;>
    (repeat' obtain ⟨_, I⟩ := I) <;> good

theorem ot_nlow (hE : W3.EE v h a b c < 0) (hx : x ∈ N3.Low v h a b c d) : Good h a b c d x := by
  obtain ⟨xi, m, sp, sq, sr, mg, ⟨m0, I⟩, p1, p2, p3, p4, p5⟩ := hx
  unfold W3.EE at *
  setup H n xi
  rcases I with I | I | I | I | I <;> (repeat' obtain ⟨_, I⟩ := I) <;> good
end tri

section p
variable (H : Game v) (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (e0 : 0 < Ex v h {h, b, d}) (le1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b})
    (le2 : Ex v h {h, b, d} ≤ Ex v h {h, a, c})
include H n g2 e0 le1 le2

theorem ot_pu (hx : x ∈ P3.U v h a b c d) : Good h a b c d x := by
  obtain ⟨xi, k, al, be, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hx
  setup H n xi
  rcases max_cases 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨u, _⟩ | ⟨u, _⟩ <;>
    rcases max_cases 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨w, _⟩ | ⟨w, _⟩ <;>
    rw [u, w] at p6 <;> rw [u] at p10 <;> rw [w] at p11 <;> good

theorem ot_plow (sig : Ex v h {h, a, c} + Ex v h {h, b, d} ≤ Ex v h {h, a, b})
    (hx : x ∈ P3.Low v h a b c d) : Good h a b c d x := by
  obtain ⟨xi, m, ja, jb, jc, jd, mg, ⟨m0, I⟩, p1, p2, p3, p4, p5⟩ := hx
  setup H n xi
  rcases I with I | I | I | I | I | I <;> (repeat' obtain ⟨_, I⟩ := I) <;> good

theorem ot_gu (sig : Ex v h {h, a, b} < Ex v h {h, a, c} + Ex v h {h, b, d})
    (hx : x ∈ PG.Upp v h a b c d) : Good h a b c d x := by
  obtain ⟨xi, k, al, be, ga, de, ⟨k0, a0, b0, c0, d0, s, I⟩, p1, p2, p3, p4, p5⟩ := hx
  setup H n xi
  rcases I with ⟨i1, i2, i3, i4, i5⟩ | ⟨ks, I | I | I | I⟩
  · rcases max_cases 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨u, _⟩ | ⟨u, _⟩ <;>
      rcases max_cases 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨w, _⟩ | ⟨w, _⟩ <;>
      rw [u] at i4 <;> rw [w] at i5 <;> good
  all_goals (repeat' obtain ⟨_, I⟩ := I) <;> good

theorem ot_gf (sig : Ex v h {h, a, b} < Ex v h {h, a, c} + Ex v h {h, b, d})
    (hx : x ∈ FG.Upp4 v h a b c d) : Good h a b c d x := by
  obtain ⟨xi, k, al, be, ga, de, I, p1, p2, p3, p4, p5⟩ := hx
  rcases I with I | ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
  · exact ot_gu H n g2 e0 le1 le2 sig ⟨xi, k, al, be, ga, de, I, p1, p2, p3, p4, p5⟩
  · setup H n xi
    good

theorem ot_glow (sig : Ex v h {h, a, b} < Ex v h {h, a, c} + Ex v h {h, b, d})
    (hx : x ∈ PG.Low v h a b c d) : Good h a b c d x := by
  obtain ⟨xi, m, ja, jb, jc, jd, mg, I, p1, p2, p3, p4, p5⟩ := hx
  setup H n xi
  rcases I with I | I | I | I | I | I <;> (repeat' obtain ⟨_, I⟩ := I) <;> good
end p

/-- Every piece point of `h`, whatever the type. -/
theorem goodu_of_pieces (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)}
    (P : IsPieces v h Kh) : ∀ x ∈ Kh, Goodu h x := by
  have zs : ∀ x ∈ Zs v h, Goodu h x := by
    intro x hx
    simp only [Zs, Set.mem_iUnion] at hx
    obtain ⟨p, hp, hx⟩ := hx
    have key : ∀ h p : Fin 5, h ≠ p → ∃ i j k : Fin 5, [h, p, i, j, k].Nodup := by decide +kernel
    obtain ⟨i, j, k, n⟩ := key h p hp
    exact ot_zp H n hx
  have mx : ∀ (h a b : Fin 5), 0 < Ex v h {h, a, b} →
      (∀ U ∈ tri h, 0 < Ex v h U → Ex v h U ≤ Ex v h {h, a, b}) →
      ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b} := by
    intro h a b bad o U hU
    by_cases q : 0 < Ex v h U
    · exact o U hU q
    · exact le_trans (not_lt.1 q) bad.le
  cases P with
  | none s hs g =>
    rintro x (hx | hx)
    exacts [ot_seg H hs g hx, zs x hx]
  | one a b c d T =>
    have g2 := lv_worst H T.nodup T.bad (mx _ _ _ T.bad fun U hU q => by
      rw [T.only U hU q])
    rintro x (hx | hx)
    exacts [(ot_arm H T.nodup g2 hx).u T.nodup, zs x hx]
  | two a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl
      exacts [le_rfl, T.le])
    rintro x (hx | hx)
    exacts [(ot_k2 H T.nodup g2 T.bac T.le hx).u T.nodup, zs x hx]
  | k a b c d T =>
    have g2 := lv_worst H T.nodup T.bab T.worst.max
    rintro x (hx | hx)
    exacts [(ot_arm H T.nodup g2 hx).u T.nodup, (ot_z H T.nodup g2 T.le hx).u T.nodup]
  | m a b c d T =>
    have g2 := lv_worst H T.nodup (lt_of_lt_of_le T.bac T.le) T.max
    rintro x (hx | hx)
    exacts [(ot_k2 H T.nodup g2 T.bac T.le hx).u T.nodup, (ot_z H T.nodup g2 T.lecd hx).u T.nodup]
  | d a b c d T hE =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x ((hx | hx) | hx)
    exacts [(ot_w H T.nodup g2 T.bbc T.le1 T.le2 hx).u T.nodup,
      (ot_dlow H T.nodup g2 T.bbc T.le1 T.le2 hE hx).u T.nodup, zs x hx]
  | n a b c d T hE =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x ((hx | hx) | hx)
    exacts [(ot_w H T.nodup g2 T.bbc T.le1 T.le2 hx).u T.nodup,
      (ot_nlow H T.nodup g2 T.bbc T.le1 T.le2 hE hx).u T.nodup, zs x hx]
  | p a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x (hx | hx)
    exacts [(ot_pu H T.nodup g2 T.bbd T.le1 T.le2 hx).u T.nodup,
      (ot_plow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).u T.nodup]
  | g a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x (hx | hx)
    exacts [(ot_gu H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).u T.nodup,
      (ot_glow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).u T.nodup]
  | tail a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    have n0 := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨ha, hb, hc, -⟩, -⟩ := n0
    have Z := TL.zdata H T (h5 h a ha) (h5 h b hb) (h5 h c hc)
    have hE : W3.EE v h a b c < 0 := by
      have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
      have := Z.sc
      have := Z.r0
      linarith
    rintro x ((hx | hx) | hx)
    exacts [(ot_w H T.nodup g2 T.bbc T.le1 T.le2 hx).u T.nodup,
      (ot_nlow H T.nodup g2 T.bbc T.le1 T.le2 hE hx).u T.nodup,
      (ot_z H T.nodup g2 T.lecd hx).u T.nodup]
  | four a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    rintro x ((hx | hx) | hx)
    exacts [(ot_pu H T.nodup g2 T.bbd T.le1 T.le2 hx).u T.nodup,
      (ot_plow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).u T.nodup,
      (ot_z H T.nodup g2 T.lecd hx).u T.nodup]
  | fourG a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    rintro x ((hx | hx) | hx)
    exacts [(ot_gf H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).u T.nodup,
      (ot_glow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).u T.nodup,
      (ot_z H T.nodup g2 T.lecd hx).u T.nodup]

/-- All piece points are imputations. -/
theorem imp_of_pieces {h : Fin 5} {Kh : Set (Fin 5 → ℝ)} (P : IsPieces v h Kh) :
    ∀ x ∈ Kh, x ∈ VNM.imputations v := by
  intro x hx
  cases P <;>
    simp only [Set.mem_union, Zs, Set.mem_iUnion, Seg', ArmA, ZK, KK, MK, K2, PW, PS, PZ, PM, PL,
      W3.W, D3.Low, N3.Low, P3.U, P3.Low, PG.Upp, PG.Low, FG.Upp4, Zp, Set.mem_setOf_eq] at hx <;>
    casesm* _ ∨ _, _ ∧ _, ∃ _, _ <;> assumption

/-- Lemma O: `x_h <= .17` and `x_j >= .11` on every piece of `h`. -/
theorem lemma_O (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)} (P : IsPieces v h Kh)
    {x : Fin 5 → ℝ} (hx : x ∈ Kh) : x h ≤ 17/100 ∧ ∀ j, j ≠ h → 11/100 ≤ x j :=
  have g := goodu_of_pieces H h5 P x hx
  ⟨g.1, fun j hj => (g.2 j hj).1⟩

/-- Lemma T: a piece point of `h` holds every triple without `h`, with `x(T) >= .56`. -/
theorem lemma_T (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)} (P : IsPieces v h Kh)
    {x : Fin 5 → ℝ} (hx : x ∈ Kh)
    {T : Finset (Fin 5)} (c : T.card = 3) (hT : h ∉ T) :
    14/25 ≤ ∑ i ∈ T, x i ∧ v T ≤ ∑ i ∈ T, x i := by
  have g := goodu_of_pieces H h5 P x hx
  have key : ∀ (h : Fin 5) (T : Finset (Fin 5)), T.card = 3 → h ∉ T →
      ∃ d, d ≠ h ∧ T = Finset.univ \ {h, d} := by decide +kernel
  obtain ⟨d, hd, e⟩ := key h T c hT
  have s := Finset.sum_sdiff (f := x) (Finset.subset_univ ({h, d} : Finset (Fin 5)))
  rw [← e, Finset.sum_pair hd.symm, (imp_of_pieces P x hx).1, H.univ] at s
  have := (g.2 d hd).2
  have := (H.three T c).2
  constructor <;> linarith

#print axioms lemma_O
#print axioms lemma_T

end VNM.Tops
