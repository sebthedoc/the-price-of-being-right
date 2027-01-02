import LemOT
/-! The pair lemma (section 4 of H5-INTERNAL-BY-HAND) for every `IsPieces` set, pieces uncut. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

theorem pairs4 (H : Game v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) :
    (7/25 ≤ v {a, b} ∧ v {a, b} ≤ 7/20) ∧ (7/25 ≤ v {a, c} ∧ v {a, c} ≤ 7/20) ∧
    (7/25 ≤ v {a, d} ∧ v {a, d} ≤ 7/20) ∧ (7/25 ≤ v {b, c} ∧ v {b, c} ≤ 7/20) ∧
    (7/25 ≤ v {b, d} ∧ v {b, d} ≤ 7/20) ∧ (7/25 ≤ v {c, d} ∧ v {c, d} ≤ 7/20) := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨-, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  have two : ∀ p q : Fin 5, p ≠ q → 7/25 ≤ v {p, q} ∧ v {p, q} ≤ 7/20 :=
    fun p q e => H.two _ (Finset.card_pair e)
  exact ⟨two _ _ ab, two _ _ ac, two _ _ ad, two _ _ bc, two _ _ bd, two _ _ cd⟩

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

theorem pl_arm (H : Game v) (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (hx : x ∈ ArmA v h a b c d)  :
    v {a, b} < x a + x b ∧ v {a, c} < x a + x c ∧ v {a, d} < x a + x d ∧ v {b, c} < x b + x c ∧ v {b, d} < x b + x d ∧ v {c, d} < x c + x d := by
  obtain ⟨xi, e1, e2, e3, hc⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  rcases hc with ⟨p, q, r, s⟩ | ⟨p, q, r⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
theorem pl_z (H : Game v) (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (le : Ex v h {h, c, d} ≤ Ex v h {h, a, b})
    (hx : x ∈ ZK v h a b c d)  :
    v {a, b} ≤ x a + x b ∧ v {a, c} ≤ x a + x c ∧ v {a, d} ≤ x a + x d ∧ v {b, c} ≤ x b + x c ∧ v {b, d} ≤ x b + x d ∧ v {c, d} ≤ x c + x d := by
  obtain ⟨xi, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
section two
variable (H : Game v) (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (e0 : 0 < Ex v h {h, a, c}) (le : Ex v h {h, a, c} ≤ Ex v h {h, a, b})
include H n g2 e0 le

theorem pl_pw (hx : x ∈ PW v h a b c d) :
    v {a, b} ≤ x a + x b ∧ v {a, c} ≤ x a + x c ∧ (x a + x d < v {a, d} → 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2) ∧ v {b, c} ≤ x b + x c ∧ v {b, d} ≤ x b + x d ∧ v {c, d} ≤ x c + x d := by
  obtain ⟨xi, k, al, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith

theorem pl_ps (hx : x ∈ PS v h a b c d) :
    v {a, b} < x a + x b ∧ v {a, c} < x a + x c ∧ v {a, d} < x a + x d ∧ v {b, c} < x b + x c ∧ v {b, d} < x b + x d ∧ v {c, d} < x c + x d := by
  obtain ⟨xi, p1, p2, p3, p4, p5, p6, p7⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  have x0 := xi.2 h
  rw [H.single] at x0
  unfold k1 lam at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith

theorem pl_pz (hx : x ∈ PZ v h a b c d) :
    v {a, b} < x a + x b ∧ v {a, c} < x a + x c ∧ v {a, d} < x a + x d ∧ v {b, c} < x b + x c ∧ v {b, d} < x b + x d ∧ v {c, d} < x c + x d := by
  obtain ⟨xi, p1, p2, p3, p4, p5, p6⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  unfold k1 lam at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith

theorem pl_pm (hx : x ∈ PM v h a b c d) :
    v {a, b} < x a + x b ∧ v {a, c} < x a + x c ∧ v {a, d} < x a + x d ∧ v {b, c} < x b + x c ∧ v {b, d} < x b + x d ∧ v {c, d} < x c + x d := by
  obtain ⟨xi, p1, p2, p3, p4, p5, p6⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  unfold ks k1 lam at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith

theorem pl_pl (hx : x ∈ PL v h a b c d) :
    v {a, b} < x a + x b ∧ v {a, c} < x a + x c ∧ v {a, d} < x a + x d ∧ v {b, c} < x b + x c ∧ v {b, d} < x b + x d ∧ v {c, d} < x c + x d := by
  obtain ⟨xi, p1, p2, p3, p4, p5⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  unfold ks k1 lam at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith



end two

section tri
variable (H : Game v) (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (e0 : 0 < Ex v h {h, b, c}) (le1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b})
    (le2 : Ex v h {h, b, c} ≤ Ex v h {h, a, c})
include H n g2 e0 le1 le2

theorem pl_w (hx : x ∈ W3.W v h a b c d)  :
    v {a, b} ≤ x a + x b ∧ v {a, c} ≤ x a + x c ∧ (x a + x d < v {a, d} → 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2) ∧ v {b, c} ≤ x b + x c ∧ (x b + x d < v {b, d} → 0 < 2 * v {h, a, b} + 2 * v {h, b, c} + v {h, d} + v {b, d} - 3 * v {h, b} - 2) ∧ (x c + x d < v {c, d} → 0 < 2 * v {h, a, c} + 2 * v {h, b, c} + v {h, d} + v {c, d} - 3 * v {h, c} - 2) := by
  obtain ⟨xi, k, s, k0, ke, ⟨t, mu, sm, mu0, st⟩, ssum, xh, xd, hh⟩ := hx
  obtain ⟨q0, r0⟩ := hh 0
  obtain ⟨q1, r1⟩ := hh 1
  obtain ⟨q2, r2⟩ := hh 2
  simp [W3.P, W3.ex, W3.De] at q0 r0 q1 r1 q2 r2
  unfold W3.EE at ssum
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  fin_cases t
  · have u := sm 1 (by decide)
    have w := sm 2 (by decide)
    simp at st
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
  · have u := sm 0 (by decide)
    have w := sm 2 (by decide)
    simp at st
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
  · have u := sm 0 (by decide)
    have w := sm 1 (by decide)
    simp at st
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
theorem pl_dlow (hE : 0 ≤ W3.EE v h a b c) (hx : x ∈ D3.Low v h a b c d)  :
    v {a, b} < x a + x b ∧ v {a, c} < x a + x c ∧ v {a, d} < x a + x d ∧ v {b, c} < x b + x c ∧ v {b, d} < x b + x d ∧ v {c, d} < x c + x d := by
  obtain ⟨xi, m, sp, sq, sr, mg, ⟨m0, I⟩, p1, p2, p3, p4, p5⟩ := hx
  unfold W3.EE at *
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  rcases I with I | I | I | I | I | I | I | I | I | I | I <;>
    (repeat' obtain ⟨_, I⟩ := I) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
theorem pl_nlow (hE : W3.EE v h a b c < 0) (hx : x ∈ N3.Low v h a b c d)  :
    v {a, b} < x a + x b ∧ v {a, c} < x a + x c ∧ v {a, d} < x a + x d ∧ v {b, c} < x b + x c ∧ v {b, d} < x b + x d ∧ v {c, d} < x c + x d := by
  obtain ⟨xi, m, sp, sq, sr, mg, ⟨m0, I⟩, p1, p2, p3, p4, p5⟩ := hx
  unfold W3.EE at *
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  rcases I with I | I | I | I | I <;> (repeat' obtain ⟨_, I⟩ := I) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith

end tri

section p
variable (H : Game v) (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (e0 : 0 < Ex v h {h, b, d}) (le1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b})
    (le2 : Ex v h {h, b, d} ≤ Ex v h {h, a, c})
include H n g2 e0 le1 le2

theorem pl_pu (hx : x ∈ P3.U v h a b c d)  :
    v {a, b} ≤ x a + x b ∧ v {a, c} ≤ x a + x c ∧ (x a + x d < v {a, d} → 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2) ∧ (x b + x c < v {b, c} → 0 < 2 * v {h, a, b} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2) ∧ v {b, d} ≤ x b + x d ∧ v {c, d} ≤ x c + x d := by
  obtain ⟨xi, k, al, be, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  rcases max_cases 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨u, _⟩ | ⟨u, _⟩ <;>
    rcases max_cases 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨w, _⟩ | ⟨w, _⟩ <;>
    rw [u, w] at p6 <;> rw [u] at p10 <;> rw [w] at p11 <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
theorem pl_plow (sig : Ex v h {h, a, c} + Ex v h {h, b, d} ≤ Ex v h {h, a, b})
    (hx : x ∈ P3.Low v h a b c d)  :
    v {a, b} < x a + x b ∧ v {a, c} < x a + x c ∧ v {a, d} < x a + x d ∧ v {b, c} < x b + x c ∧ v {b, d} < x b + x d ∧ v {c, d} < x c + x d := by
  obtain ⟨xi, m, ja, jb, jc, jd, mg, ⟨m0, I⟩, p1, p2, p3, p4, p5⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  rcases I with I | I | I | I | I | I <;> (repeat' obtain ⟨_, I⟩ := I) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
theorem pl_gu (sig : Ex v h {h, a, b} < Ex v h {h, a, c} + Ex v h {h, b, d})
    (hx : x ∈ PG.Upp v h a b c d)  :
    v {a, b} ≤ x a + x b ∧ v {a, c} ≤ x a + x c ∧ (x a + x d < v {a, d} → 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2) ∧ (x b + x c < v {b, c} → 0 < 2 * v {h, a, b} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2) ∧ v {b, d} ≤ x b + x d ∧ v {c, d} ≤ x c + x d := by
  obtain ⟨xi, k, al, be, ga, de, ⟨k0, a0, b0, c0, d0, s, I⟩, p1, p2, p3, p4, p5⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  rcases I with ⟨i1, i2, i3, i4, i5⟩ | ⟨ks, I | I | I | I⟩
  · rcases max_cases 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨u, _⟩ | ⟨u, _⟩ <;>
      rcases max_cases 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨w, _⟩ | ⟨w, _⟩ <;>
      rw [u] at i4 <;> rw [w] at i5 <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
  all_goals (repeat' obtain ⟨_, I⟩ := I) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
theorem pl_gf (sig : Ex v h {h, a, b} < Ex v h {h, a, c} + Ex v h {h, b, d})
    (hx : x ∈ FG.Upp4 v h a b c d)  :
    v {a, b} ≤ x a + x b ∧ v {a, c} ≤ x a + x c ∧ (x a + x d < v {a, d} → 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2) ∧ (x b + x c < v {b, c} → 0 < 2 * v {h, a, b} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2) ∧ v {b, d} ≤ x b + x d ∧ v {c, d} ≤ x c + x d := by
  obtain ⟨xi, k, al, be, ga, de, I, p1, p2, p3, p4, p5⟩ := hx
  rcases I with I | ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
  · exact pl_gu H n g2 e0 le1 le2 sig ⟨xi, k, al, be, ga, de, I, p1, p2, p3, p4, p5⟩
  · setup H n xi
    obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith
theorem pl_glow (sig : Ex v h {h, a, b} < Ex v h {h, a, c} + Ex v h {h, b, d})
    (hx : x ∈ PG.Low v h a b c d)  :
    (v {a, b} ≤ x a + x b ∧ v {a, c} ≤ x a + x c ∧ v {a, d} ≤ x a + x d ∧ v {b, c} ≤ x b + x c ∧ v {b, d} ≤ x b + x d ∧ v {c, d} ≤ x c + x d) ∧ (x h ≤ lv v h → v {a, b} < x a + x b ∧ v {a, c} < x a + x c ∧ v {a, d} < x a + x d ∧ v {b, c} < x b + x c ∧ v {b, d} < x b + x d ∧ v {c, d} < x c + x d) := by
  obtain ⟨xi, m, ja, jb, jc, jd, mg, I, p1, p2, p3, p4, p5⟩ := hx
  setup H n xi
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  rcases I with I | I | I | I | I | I <;> (repeat' obtain ⟨_, I⟩ := I) <;> refine ⟨?_, fun _ => ?_⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith

end p

/-- The pair `ij` is a cut pair at `i`: two bad triples `hiu`, `hiw` with `J0 > 0`, `j` the fourth partner. -/
def CutP (v : Finset (Fin 5) → ℝ) (h i j : Fin 5) : Prop :=
  ∃ u w, [h, i, u, w, j].Nodup ∧ 0 < Ex v h {h, i, u} ∧ 0 < Ex v h {h, i, w} ∧
    0 < 2 * v {h, i, u} + 2 * v {h, i, w} + v {h, j} + v {i, j} - 3 * v {h, i} - 2

/-- Every pair of partners is held by `x`, unless it is a cut pair. -/
def HeldC (v : Finset (Fin 5) → ℝ) (h : Fin 5) (x : Fin 5 → ℝ) : Prop :=
  ∀ i j, i ≠ h → j ≠ h → i ≠ j → v {i, j} ≤ x i + x j ∨ CutP v h i j ∨ CutP v h j i

/-- Every pair of partners is strictly held by `x`. -/
def HeldS (v : Finset (Fin 5) → ℝ) (h : Fin 5) (x : Fin 5 → ℝ) : Prop :=
  ∀ i j, i ≠ h → j ≠ h → i ≠ j → v {i, j} < x i + x j

theorem all_pairs {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) (R : Fin 5 → Fin 5 → Prop)
    (sym : ∀ i j, R i j → R j i) (ab : R a b) (ac : R a c) (ad : R a d) (bc : R b c) (bd : R b d)
    (cd : R c d) : ∀ i j, i ≠ h → j ≠ h → i ≠ j → R i j := by
  intro i j hi hj ij
  have m : ∀ k : Fin 5, k ≠ h → k = a ∨ k = b ∨ k = c ∨ k = d := fun k hk => by
    have : k ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ k
    simpa [hk] using this
  rcases m i hi with rfl | rfl | rfl | rfl <;> rcases m j hj with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl ij
    | assumption
    | exact sym _ _ (by assumption)

theorem heldS {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) {x : Fin 5 → ℝ}
    (q : v {a, b} < x a + x b ∧ v {a, c} < x a + x c ∧ v {a, d} < x a + x d ∧
      v {b, c} < x b + x c ∧ v {b, d} < x b + x d ∧ v {c, d} < x c + x d) : HeldS v h x := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q
  exact all_pairs n (fun i j => v {i, j} < x i + x j)
    (fun i j r => by rwa [Finset.pair_comm, add_comm]) q1 q2 q3 q4 q5 q6

theorem HeldS.weak {h : Fin 5} {x : Fin 5 → ℝ} (s : HeldS v h x) : HeldC v h x :=
  fun i j hi hj ij => Or.inl (s i j hi hj ij).le

theorem heldC {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) {x : Fin 5 → ℝ}
    (ab : v {a, b} ≤ x a + x b ∨ CutP v h a b ∨ CutP v h b a)
    (ac : v {a, c} ≤ x a + x c ∨ CutP v h a c ∨ CutP v h c a)
    (ad : v {a, d} ≤ x a + x d ∨ CutP v h a d ∨ CutP v h d a)
    (bc : v {b, c} ≤ x b + x c ∨ CutP v h b c ∨ CutP v h c b)
    (bd : v {b, d} ≤ x b + x d ∨ CutP v h b d ∨ CutP v h d b)
    (cd : v {c, d} ≤ x c + x d ∨ CutP v h c d ∨ CutP v h d c) : HeldC v h x :=
  all_pairs n (fun i j => v {i, j} ≤ x i + x j ∨ CutP v h i j ∨ CutP v h j i)
    (fun i j r => by
      rw [Finset.pair_comm, add_comm]
      exact r.imp id Or.symm) ab ac ad bc bd cd

theorem heldW {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) {x : Fin 5 → ℝ}
    (q : v {a, b} ≤ x a + x b ∧ v {a, c} ≤ x a + x c ∧ v {a, d} ≤ x a + x d ∧
      v {b, c} ≤ x b + x c ∧ v {b, d} ≤ x b + x d ∧ v {c, d} ≤ x c + x d) : HeldC v h x := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q
  exact heldC n (.inl q1) (.inl q2) (.inl q3) (.inl q4) (.inl q5) (.inl q6)

/-- A cut pair from the inequality "short implies `J0 > 0`". -/
theorem orCut {h i j u w : Fin 5} {x : Fin 5 → ℝ} (n : [h, i, u, w, j].Nodup)
    (bu : 0 < Ex v h {h, i, u}) (bw : 0 < Ex v h {h, i, w})
    (q : x i + x j < v {i, j} →
      0 < 2 * v {h, i, u} + 2 * v {h, i, w} + v {h, j} + v {i, j} - 3 * v {h, i} - 2) :
    v {i, j} ≤ x i + x j ∨ CutP v h i j ∨ CutP v h j i := by
  rcases le_or_gt (v {i, j}) (x i + x j) with r | r
  · exact .inl r
  · exact .inr (.inl ⟨u, w, n, bu, bw, q r⟩)

theorem seg_held (H : Game v) {h s : Fin 5} {x : Fin 5 → ℝ} (hs : h ≠ s)
    (hx : x ∈ Seg' v h s) : HeldS v h x := by
  obtain ⟨xi, p1, p2⟩ := hx
  have key : ∀ h s : Fin 5, h ≠ s → ∃ a b c : Fin 5, [h, s, a, b, c].Nodup := by decide +kernel
  obtain ⟨a, b, c, n⟩ := key h s hs
  apply heldS n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, ha, hb, hc⟩, ⟨sa, sb, sc⟩, -⟩ := n0
  have u1 := p2 a (Ne.symm ha) (Ne.symm sa)
  have u2 := p2 b (Ne.symm hb) (Ne.symm sb)
  have u3 := p2 c (Ne.symm hc) (Ne.symm sc)
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  setup H n xi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem zp_held (H : Game v) {h p : Fin 5} {x : Fin 5 → ℝ} (hp : h ≠ p)
    (hx : x ∈ Zp v h p) : HeldC v h x := by
  obtain ⟨xi, p1, p2, p3, p4, p5⟩ := hx
  have key : ∀ h p : Fin 5, h ≠ p → ∃ i j k : Fin 5, [h, p, i, j, k].Nodup := by decide +kernel
  obtain ⟨i, j, k, n⟩ := key h p hp
  apply heldW n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, hi, hj, hk⟩, -⟩ := n0
  have u1 := p4 i hi
  have u2 := p4 j hj
  have u3 := p4 k hk
  have f : v (Finset.univ.erase p) ≤ 18/25 :=
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  setup H n xi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The pair lemma: a piece point holds every pair of partners that is not a cut pair. -/
theorem heldC_of_pieces (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)}
    (P : IsPieces v h Kh) : ∀ x ∈ Kh, HeldC v h x := by
  have zs : ∀ x ∈ Zs v h, HeldC v h x := by
    intro x hx
    simp only [Zs, Set.mem_iUnion] at hx
    obtain ⟨p, hp, hx⟩ := hx
    exact zp_held H hp hx
  have mx : ∀ (h a b : Fin 5), 0 < Ex v h {h, a, b} →
      (∀ U ∈ tri h, 0 < Ex v h U → Ex v h U ≤ Ex v h {h, a, b}) →
      ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b} := by
    intro h a b bad o U hU
    by_cases q : 0 < Ex v h U
    · exact o U hU q
    · exact le_trans (not_lt.1 q) bad.le

  have key : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup →
      [h, a, b, c, d].Nodup ∧ [h, b, a, c, d].Nodup ∧ [h, c, a, b, d].Nodup ∧
      [h, b, a, d, c].Nodup := by decide +kernel
  have uu : ∀ {a b c d : Fin 5} {x : Fin 5 → ℝ}, [h, a, b, c, d].Nodup →
      0 < Ex v h {h, a, b} → 0 < Ex v h {h, a, c} → 0 < Ex v h {h, b, d} →
      v {a, b} ≤ x a + x b ∧ v {a, c} ≤ x a + x c ∧ (x a + x d < v {a, d} → 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2) ∧ (x b + x c < v {b, c} → 0 < 2 * v {h, a, b} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2) ∧ v {b, d} ≤ x b + x d ∧ v {c, d} ≤ x c + x d →
      HeldC v h x := by
    intro a b c d x n bab bac bbd q
    obtain ⟨n1, -, -, n4⟩ := key h a b c d n
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q
    have e : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm b a]
    refine heldC n (.inl q1) (.inl q2) (orCut n1 bab bac q3)
      (orCut (u := a) (w := d) n4 (by rwa [e]) bbd (by rwa [e])) (.inl q5) (.inl q6)
  have w3 : ∀ {a b c d : Fin 5}, [h, a, b, c, d].Nodup →
      2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1 →
      0 < Ex v h {h, a, b} → 0 < Ex v h {h, a, c} → 0 < Ex v h {h, b, c} →
      Ex v h {h, a, c} ≤ Ex v h {h, a, b} → Ex v h {h, b, c} ≤ Ex v h {h, a, c} →
      ∀ x ∈ W3.W v h a b c d, HeldC v h x := by
    intro a b c d n g2 bab bac bbc le1 le2 x hx
    obtain ⟨n1, n2, n3, -⟩ := key h a b c d n
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := pl_w H n g2 bbc le1 le2 hx
    have e : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm b a]
    have f : ({h, c, a} : Finset (Fin 5)) = {h, a, c} := by rw [Finset.pair_comm c a]
    have g : ({h, c, b} : Finset (Fin 5)) = {h, b, c} := by rw [Finset.pair_comm c b]
    exact heldC n (.inl q1) (.inl q2) (orCut n1 bab bac q3) (.inl q4)
      (orCut (u := a) (w := c) n2 (by rwa [e]) bbc (by rwa [e]))
      (orCut (u := a) (w := b) n3 (by rwa [f]) (by rwa [g]) (by rwa [f, g]))
  have k2 : ∀ {a b c d : Fin 5}, [h, a, b, c, d].Nodup →
      2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1 →
      0 < Ex v h {h, a, c} → Ex v h {h, a, c} ≤ Ex v h {h, a, b} →
      ∀ x ∈ K2 v h a b c d, HeldC v h x := by
    intro a b c d n g2 bac le x hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := pl_pw H n g2 bac le hx
      exact heldC n (.inl q1) (.inl q2) (orCut n (lt_of_lt_of_le bac le) bac q3) (.inl q4)
        (.inl q5) (.inl q6)
    exacts [(heldS n (pl_ps H n g2 bac le hx)).weak, (heldS n (pl_pz H n g2 bac le hx)).weak,
      (heldS n (pl_pm H n g2 bac le hx)).weak, (heldS n (pl_pl H n g2 bac le hx)).weak]
  cases P with
  | none s hs g =>
    rintro x (hx | hx)
    exacts [(seg_held H hs hx).weak, zs x hx]
  | one a b c d T =>
    have g2 := lv_worst H T.nodup T.bad (mx _ _ _ T.bad fun U hU q => by
      rw [T.only U hU q])
    rintro x (hx | hx)
    exacts [(heldS T.nodup (pl_arm H T.nodup g2 hx)).weak, zs x hx]
  | two a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl
      exacts [le_rfl, T.le])
    rintro x (hx | hx)
    exacts [k2 T.nodup g2 T.bac T.le x hx, zs x hx]
  | k a b c d T =>
    have g2 := lv_worst H T.nodup T.bab T.worst.max
    rintro x (hx | hx)
    exacts [(heldS T.nodup (pl_arm H T.nodup g2 hx)).weak, heldW T.nodup (pl_z H T.nodup g2 T.le hx)]
  | m a b c d T =>
    have g2 := lv_worst H T.nodup (lt_of_lt_of_le T.bac T.le) T.max
    rintro x (hx | hx)
    exacts [k2 T.nodup g2 T.bac T.le x hx, heldW T.nodup (pl_z H T.nodup g2 T.lecd hx)]
  | d a b c d T hE =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x ((hx | hx) | hx)
    exacts [w3 T.nodup g2 T.bab T.bac T.bbc T.le1 T.le2 x hx,
      (heldS T.nodup (pl_dlow H T.nodup g2 T.bbc T.le1 T.le2 hE hx)).weak, zs x hx]
  | n a b c d T hE =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x ((hx | hx) | hx)
    exacts [w3 T.nodup g2 T.bab T.bac T.bbc T.le1 T.le2 x hx,
      (heldS T.nodup (pl_nlow H T.nodup g2 T.bbc T.le1 T.le2 hE hx)).weak, zs x hx]
  | p a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x (hx | hx)
    exacts [uu T.nodup T.bab T.bac T.bbd (pl_pu H T.nodup g2 T.bbd T.le1 T.le2 hx),
      (heldS T.nodup (pl_plow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx)).weak]
  | g a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x (hx | hx)
    exacts [uu T.nodup T.bab T.bac T.bbd (pl_gu H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx),
      heldW T.nodup (pl_glow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).1]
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
    exacts [w3 T.nodup g2 T.bab T.bac T.bbc T.le1 T.le2 x hx,
      (heldS T.nodup (pl_nlow H T.nodup g2 T.bbc T.le1 T.le2 hE hx)).weak,
      heldW T.nodup (pl_z H T.nodup g2 T.lecd hx)]
  | four a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    rintro x ((hx | hx) | hx)
    exacts [uu T.nodup T.bab T.bac T.bbd (pl_pu H T.nodup g2 T.bbd T.le1 T.le2 hx),
      (heldS T.nodup (pl_plow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx)).weak,
      heldW T.nodup (pl_z H T.nodup g2 T.lecd hx)]
  | fourG a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    rintro x ((hx | hx) | hx)
    exacts [uu T.nodup T.bab T.bac T.bbd (pl_gf H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx),
      heldW T.nodup (pl_glow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).1,
      heldW T.nodup (pl_z H T.nodup g2 T.lecd hx)]


#print axioms heldC_of_pieces
#print axioms seg_held

end VNM.Tops
