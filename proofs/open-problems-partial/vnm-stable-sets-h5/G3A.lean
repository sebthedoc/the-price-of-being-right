import W1
import W2
import W3
import W4

/-! `OpenG3` from the generated cases `w_*`. -/

set_option maxHeartbeats 4000000
set_option linter.all false

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

theorem tri_pair : ∀ p q j u w : Fin 5, [p, q, j].Nodup → [p, u, w].Nodup →
    ({p, q, j} : Finset (Fin 5)) = {p, u, w} → (q = u ∧ j = w) ∨ (q = w ∧ j = u) := by
  decide +kernel

theorem cd_pair : ∀ p j c d : Fin 5, p ≠ j → ({p, j} : Finset (Fin 5)) = {c, d} →
    (c = p ∧ d = j) ∨ (c = j ∧ d = p) := by decide +kernel

theorem ab_pair : ∀ p q j r s a b : Fin 5, [p, q, j, r, s].Nodup → a ≠ b → a ≠ p → a ≠ q → a ≠ j →
    b ≠ p → b ≠ q → b ≠ j → (a = r ∧ b = s) ∨ (a = s ∧ b = r) := by decide +kernel

theorem openG3 (H : Game v) (h5 : H5 v) : OpenG3 v := by
  intro p q j a b c d x y P n3 T' ecd xm xh yh bp gq tight gp gqq gj
  have n30 := n3
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n30
  obtain ⟨⟨pq, pj⟩, qj⟩ := n30
  obtain ⟨Kp, Cp, Dp, hyC⟩ := P.ym
  have hyK := Dp.subset hyC
  have full := full_of_cutpieces H h5 Dp y hyC
  have G := held2_of_pieces H h5 Dp.isPieces hyK yh
  have n'0 := T'.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n'0
  obtain ⟨⟨qa, qb, qc, qd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n'0
  -- both pairs of `x` at `q` are loose
  have lqp : v {q, p} < x q + x p := by
    have := G.two q (Ne.symm pq)
    rw [Finset.pair_comm] at this
    linarith
  have lqj : v {q, j} < x q + x j := by
    have := full q j (Ne.symm pq) (Ne.symm pj) qj
    linarith
  have pcd := cd_pair p j c d pj ecd
  have eS : ({q, c, d} : Finset (Fin 5)) = {p, q, j} := by
    rcases pcd with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      exact Finset.insert_comm q p {j}
    · rw [e1, e2, Finset.pair_comm j p]
      exact Finset.insert_comm q p {j}
  have t : x q + x c + x d = v {q, c, d} := by
    rw [eS]
    rcases pcd with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> linarith
  have lc : v {q, c} < x q + x c := by
    rcases pcd with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] <;> assumption
  have ld : v {q, d} < x q + x d := by
    rcases pcd with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] <;> assumption
  have gq' : Ex v q {q, c, d} ≤ 0 := by rw [eS]; exact gq
  obtain ⟨kq, ga, de, k0, kk, gapos, depos, sq, e0, e1, e2, e3, e4⟩ :=
    g3x H h5 T' xm xh t gq' lc ld
  have Py := Dp.isPieces
  have yz := P.yz
  cases Py with
  | none s hs g =>
    exfalso
    exact absurd bp (not_lt.2 (g _ (tri_mem p q j n3)))
  | one a2 b2 c2 d2 T =>
    have ym : y ∈ ArmA v p a2 b2 c2 d2 := by
      rcases hyK with hy | hz
      · exact hy
      · exfalso
        simp only [Zs, Set.mem_iUnion] at hz
        obtain ⟨s, hs, hz⟩ := hz
        exact yz (.zp s hs hz)
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      have e := only
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_one_ab_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_one_ab_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_one_ab_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_one_ab_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_one_ba_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_one_ba_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_one_ba_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_one_ba_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
  | two a2 b2 c2 d2 T =>
    have ym : y ∈ PW v p a2 b2 c2 d2 ∪ PS v p a2 b2 c2 d2 ∪ PZ v p a2 b2 c2 d2 ∪ PM v p a2 b2 c2 d2 ∪ PL v p a2 b2 c2 d2 := by
      rcases hyK with hy | hz
      · exact hy
      · exfalso
        simp only [Zs, Set.mem_iUnion] at hz
        obtain ⟨s, hs, hz⟩ := hz
        exact yz (.zp s hs hz)
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) ∨ (q = a2 ∧ j = c2) ∨ (q = c2 ∧ j = a2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      rcases only with e | e
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_two_ab_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_two_ab_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_two_ab_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_two_ab_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_two_ba_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_two_ba_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_two_ba_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_two_ba_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 c2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_two_ac_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_two_ac_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_two_ac_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_two_ac_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 a2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_two_ca_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_two_ca_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_two_ca_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_two_ca_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
  | k a2 b2 c2 d2 T =>
    have ym : y ∈ ArmA v p a2 b2 c2 d2 := by
      rcases hyK with hy | hz
      · exact hy
      · exfalso
        exact yz (.k a2 b2 c2 d2 T hz)
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) ∨ (q = c2 ∧ j = d2) ∨ (q = d2 ∧ j = c2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      rcases only with e | e
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_k_ab_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_k_ab_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_k_ab_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_k_ab_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_k_ba_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_k_ba_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_k_ba_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_k_ba_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ d2 ∧ b ≠ p ∧ b ≠ d2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 d2 a2 b2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_k_cd_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_k_cd_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_k_cd_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_k_cd_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p d2 c2 a2 b2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_k_dc_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_k_dc_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_k_dc_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_k_dc_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
  | m a2 b2 c2 d2 T =>
    have ym : y ∈ PW v p a2 b2 c2 d2 ∪ PS v p a2 b2 c2 d2 ∪ PZ v p a2 b2 c2 d2 ∪ PM v p a2 b2 c2 d2 ∪ PL v p a2 b2 c2 d2 := by
      rcases hyK with hy | hz
      · exact hy
      · exfalso
        exact yz (.m a2 b2 c2 d2 T hz)
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) ∨ (q = a2 ∧ j = c2) ∨ (q = c2 ∧ j = a2) ∨ (q = c2 ∧ j = d2) ∨ (q = d2 ∧ j = c2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      rcases only with e | e | e
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_ab_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_ab_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_ab_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_ab_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_ba_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_ba_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_ba_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_ba_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 c2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_ac_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_ac_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_ac_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_ac_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 a2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_ca_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_ca_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_ca_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_ca_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ d2 ∧ b ≠ p ∧ b ≠ d2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 d2 a2 b2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_cd_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_cd_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_cd_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_cd_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p d2 c2 a2 b2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_dc_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_dc_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_m_dc_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_m_dc_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
  | d a2 b2 c2 d2 T hE =>
    have ym : y ∈ W3.W v p a2 b2 c2 d2 ∪ D3.Low v p a2 b2 c2 d2 := by
      rcases hyK with hy | hz
      · exact hy
      · exfalso
        simp only [Zs, Set.mem_iUnion] at hz
        obtain ⟨s, hs, hz⟩ := hz
        exact yz (.zp s hs hz)
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) ∨ (q = a2 ∧ j = c2) ∨ (q = c2 ∧ j = a2) ∨ (q = b2 ∧ j = c2) ∨ (q = c2 ∧ j = b2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      rcases only with e | e | e
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_ab_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_ab_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_ab_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_ab_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_ba_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_ba_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_ba_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_ba_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 c2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_ac_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_ac_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_ac_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_ac_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 a2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_ca_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_ca_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_ca_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_ca_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 c2 a2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_bc_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_bc_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_bc_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_bc_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 b2 a2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_cb_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_cb_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_dd_cb_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_dd_cb_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
  | n a2 b2 c2 d2 T hE =>
    have ym : y ∈ W3.W v p a2 b2 c2 d2 ∪ N3.Low v p a2 b2 c2 d2 := by
      rcases hyK with hy | hz
      · exact hy
      · exfalso
        simp only [Zs, Set.mem_iUnion] at hz
        obtain ⟨s, hs, hz⟩ := hz
        exact yz (.zp s hs hz)
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) ∨ (q = a2 ∧ j = c2) ∨ (q = c2 ∧ j = a2) ∨ (q = b2 ∧ j = c2) ∨ (q = c2 ∧ j = b2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      rcases only with e | e | e
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_ab_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_ab_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_ab_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_ab_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_ba_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_ba_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_ba_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_ba_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 c2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_ac_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_ac_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_ac_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_ac_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 a2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_ca_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_ca_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_ca_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_ca_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 c2 a2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_bc_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_bc_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_bc_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_bc_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 b2 a2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_cb_00 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_cb_01 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_nn_cb_10 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_nn_cb_11 H h5 T hE T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
  | p a2 b2 c2 d2 T =>
    have ym := hyK
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) ∨ (q = a2 ∧ j = c2) ∨ (q = c2 ∧ j = a2) ∨ (q = b2 ∧ j = d2) ∨ (q = d2 ∧ j = b2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      rcases only with e | e | e
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_ab_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_ab_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_ab_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_ab_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_ba_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_ba_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_ba_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_ba_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 c2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_ac_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_ac_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_ac_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_ac_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 a2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_ca_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_ca_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_ca_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_ca_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ d2 ∧ b ≠ p ∧ b ≠ d2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 d2 a2 c2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_bd_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_bd_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_bd_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_bd_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p d2 b2 a2 c2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_db_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_db_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_p_db_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_p_db_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
  | g a2 b2 c2 d2 T =>
    have ym := hyK
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) ∨ (q = a2 ∧ j = c2) ∨ (q = c2 ∧ j = a2) ∨ (q = b2 ∧ j = d2) ∨ (q = d2 ∧ j = b2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      rcases only with e | e | e
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_ab_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_ab_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_ab_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_ab_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_ba_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_ba_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_ba_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_ba_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 c2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_ac_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_ac_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_ac_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_ac_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 a2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_ca_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_ca_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_ca_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_ca_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ d2 ∧ b ≠ p ∧ b ≠ d2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 d2 a2 c2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_bd_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_bd_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_bd_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_bd_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p d2 b2 a2 c2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_db_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_db_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_g_db_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_g_db_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
  | tail a2 b2 c2 d2 T =>
    have ym : y ∈ W3.W v p a2 b2 c2 d2 ∪ N3.Low v p a2 b2 c2 d2 := by
      rcases hyK with hy | hz
      · exact hy
      · exfalso
        exact yz (.tail a2 b2 c2 d2 T hz)
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) ∨ (q = a2 ∧ j = c2) ∨ (q = c2 ∧ j = a2) ∨ (q = b2 ∧ j = c2) ∨ (q = c2 ∧ j = b2) ∨ (q = c2 ∧ j = d2) ∨ (q = d2 ∧ j = c2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      rcases only with e | e | e | e
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_ab_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_ab_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_ab_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_ab_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_ba_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_ba_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_ba_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_ba_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 c2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_ac_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_ac_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_ac_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_ac_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 a2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_ca_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_ca_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_ca_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_ca_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 c2 a2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_bc_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_bc_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_bc_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_bc_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 b2 a2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_cb_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_cb_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_cb_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_cb_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ d2 ∧ b ≠ p ∧ b ≠ d2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 d2 a2 b2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_cd_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_cd_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_cd_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_cd_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p d2 c2 a2 b2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_dc_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_dc_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_tail_dc_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_tail_dc_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
  | four a2 b2 c2 d2 T =>
    have ym : y ∈ P3.U v p a2 b2 c2 d2 ∪ P3.Low v p a2 b2 c2 d2 := by
      rcases hyK with hy | hz
      · exact hy
      · exfalso
        exact yz (.four a2 b2 c2 d2 T hz)
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) ∨ (q = a2 ∧ j = c2) ∨ (q = c2 ∧ j = a2) ∨ (q = b2 ∧ j = d2) ∨ (q = d2 ∧ j = b2) ∨ (q = c2 ∧ j = d2) ∨ (q = d2 ∧ j = c2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      rcases only with e | e | e | e
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_ab_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_ab_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_ab_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_ab_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_ba_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_ba_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_ba_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_ba_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 c2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_ac_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_ac_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_ac_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_ac_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 a2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_ca_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_ca_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_ca_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_ca_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ d2 ∧ b ≠ p ∧ b ≠ d2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 d2 a2 c2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_bd_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_bd_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_bd_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_bd_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p d2 b2 a2 c2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_db_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_db_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_db_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_db_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ d2 ∧ b ≠ p ∧ b ≠ d2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 d2 a2 b2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_cd_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_cd_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_cd_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_cd_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p d2 c2 a2 b2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_dc_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_dc_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_four_dc_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_four_dc_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
  | fourG a2 b2 c2 d2 T =>
    have ym : y ∈ FG.Upp4 v p a2 b2 c2 d2 ∪ PG.Low v p a2 b2 c2 d2 := by
      rcases hyK with hy | hz
      · exact hy
      · exfalso
        exact yz (.fourG a2 b2 c2 d2 T hz)
    have m0 := T.nodup
    have mm := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab2, ac2, ad2⟩, ⟨bc2, bd2⟩, cd2⟩ := m0
    have hq : (q = a2 ∧ j = b2) ∨ (q = b2 ∧ j = a2) ∨ (q = a2 ∧ j = c2) ∨ (q = c2 ∧ j = a2) ∨ (q = b2 ∧ j = d2) ∨ (q = d2 ∧ j = b2) ∨ (q = c2 ∧ j = d2) ∨ (q = d2 ∧ j = c2) := by
      have only := T.only _ (tri_mem p q j n3) bp
      rcases only with e | e | e | e
      all_goals
        rcases tri_pair _ _ _ _ _ n3 (by simp [*, Ne.symm]) e with h | h <;> simp [h]
    rcases hq with ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩ | ⟨f3, f4⟩
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 b2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_ab_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_ab_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_ab_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_ab_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 a2 c2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_ba_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_ba_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_ba_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_ba_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p a2 c2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_ac_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_ac_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_ac_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_ac_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ a2 ∧ b ≠ p ∧ b ≠ a2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 a2 b2 d2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_ca_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_ca_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_ca_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_ca_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ d2 ∧ b ≠ p ∧ b ≠ d2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p b2 d2 a2 c2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_bd_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_bd_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_bd_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_bd_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ b2 ∧ b ≠ p ∧ b ≠ b2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p d2 b2 a2 c2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_db_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_db_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_db_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_db_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ d2 ∧ b ≠ p ∧ b ≠ d2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p c2 d2 a2 b2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_cd_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_cd_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_cd_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_cd_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
    · subst q j
      have nab : a ≠ p ∧ a ≠ c2 ∧ b ≠ p ∧ b ≠ c2 := by
        rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        all_goals (rw [g1] at ac bc; rw [g2'] at ad bd)
        exacts [⟨ac, ad, bc, bd⟩, ⟨ad, ac, bd, bc⟩]
      obtain ⟨ap, aj, bp', bj'⟩ := nab
      rcases ab_pair p d2 c2 a2 b2 a b (by simp [*, Ne.symm]) ab ap (Ne.symm qa) aj bp' (Ne.symm qb) bj' with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_dc_00 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_dc_01 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
      · rcases pcd with ⟨g1, g2'⟩ | ⟨g1, g2'⟩
        · subst a b c d
          exact w_fourG_dc_10 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj
        · subst a b c d
          exact w_fourG_dc_11 H h5 T T' k0 kk gapos depos sq gq' e0 e1 e2 e3 e4 ym yh gp gqq gj

#print axioms openG3

end VNM.Tops
