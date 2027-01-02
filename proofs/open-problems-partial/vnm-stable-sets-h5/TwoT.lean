import U1

/-! `OpenTight` reduced to the one case where a good tight triple of the owner can have a loose pair:
the dominator is a point of a type G player `q` (`PG.BadG`), tight at `qcd`, and `{p, j} = {c, d}`. -/

set_option maxHeartbeats 1000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- The remaining case of `OpenTight`. -/
def OpenG3 (v : Finset (Fin 5) → ℝ) : Prop :=
  ∀ p q j a b c d x y, Pair v p q x y → [p, q, j].Nodup → PG.BadG v q a b c d →
    ({p, j} : Finset (Fin 5)) = {c, d} → x ∈ PG.Upp v q a b c d ∪ PG.Low v q a b c d →
    lv v q ≤ x q → lv v p ≤ y p → 0 < Ex v p {p, q, j} → Ex v q {p, q, j} ≤ 0 →
    x p + x q + x j = v {p, q, j} → y p < x p → y q < x q → y j < x j → False

/-- The tightness statement at a good triple of the owner `h`. -/
def TightR (v : Finset (Fin 5) → ℝ) (h : Fin 5) (x : Fin 5 → ℝ) (i j : Fin 5) : Prop :=
  Ex v h {h, i, j} ≤ 0 → x h + x i + x j ≤ v {h, i, j} →
    x h + x i ≤ v {h, i} ∧ x h + x j ≤ v {h, j}

theorem tightR_sym {h : Fin 5} {x : Fin 5 → ℝ} {i j : Fin 5} (r : TightR v h x i j) :
    TightR v h x j i := by
  intro e l
  rw [Finset.pair_comm j i] at e l
  have := r e (by linarith)
  exact ⟨this.2, this.1⟩

theorem tight_of_six {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) {x : Fin 5 → ℝ}
    (q : TightR v h x a b ∧ TightR v h x a c ∧ TightR v h x a d ∧ TightR v h x b c ∧
      TightR v h x b d ∧ TightR v h x c d) {i j : Fin 5} (hi : i ≠ h) (hj : j ≠ h) (ij : i ≠ j) :
    TightR v h x i j := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q
  exact all_pairs n (TightR v h x) (fun _ _ r => tightR_sym r) q1 q2 q3 q4 q5 q6 i j hi hj ij

/-- A point of `q` at or above the level, not `Z`, at a good tight triple: both pairs with `q` are
tight, unless it is the G case. -/
theorem tight_cut (H : Game v) (h5 : H5 v) {q : Fin 5} {Kq Cq : Set (Fin 5 → ℝ)}
    (C : IsCut v q Kq Cq) {x : Fin 5 → ℝ} (hx : x ∈ Cq) (xz : ¬IsZ v q x) (xh : lv v q ≤ x q)
    {i j : Fin 5} (hi : i ≠ q) (hj : j ≠ q) (ij : i ≠ j) :
    TightR v q x i j ∨ ∃ a b c d, PG.BadG v q a b c d ∧ ({i, j} : Finset (Fin 5)) = {c, d} ∧
      x ∈ PG.Upp v q a b c d ∪ PG.Low v q a b c d := by
  have zs : x ∈ Zs v q → TightR v q x i j := by
    intro m
    simp only [Zs, Set.mem_iUnion] at m
    obtain ⟨p, hp, m⟩ := m
    exact absurd (IsZ.zp p hp m) xz
  cases C with
  | none s hs g =>
    refine .inl ?_
    rcases hx with hx | hx
    · have key : ∀ h s : Fin 5, h ≠ s → ∃ b c d : Fin 5, [h, s, b, c, d].Nodup := by
        decide +kernel
      obtain ⟨b, c, d, n⟩ := key q s hs
      exact tight_of_six n (tu_none H h5 n g hx xh) hi hj ij
    · exact zs hx
  | one a b c d T =>
    refine .inl ?_
    rcases hx with hx | hx
    exacts [tight_of_six T.nodup (tu_one H h5 T hx xh) hi hj ij, zs hx]
  | k a b c d T =>
    refine .inl ?_
    rcases hx with hx | hx
    exacts [tight_of_six T.nodup (tu_k H h5 T hx xh) hi hj ij, absurd (IsZ.k a b c d T hx) xz]
  | two a b c d T =>
    refine .inl ?_
    have main : x ∈ PW v q a b c d ∪ PS v q a b c d ∪ PZ v q a b c d ∪ PM v q a b c d ∪
        PL v q a b c d → TightR v q x i j := fun m =>
      tight_of_six T.nodup (tu_two H h5 T m xh) hi hj ij
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    exacts [main (.inl (.inl (.inl (.inl hx.1)))), main (.inl (.inl (.inl (.inr hx)))),
      main (.inl (.inl (.inr hx))), main (.inl (.inr hx)), main (.inr hx), zs hx]
  | m a b c d T =>
    refine .inl ?_
    have main : x ∈ PW v q a b c d ∪ PS v q a b c d ∪ PZ v q a b c d ∪ PM v q a b c d ∪
        PL v q a b c d → TightR v q x i j := fun m =>
      tight_of_six T.nodup (tu_m H h5 T m xh) hi hj ij
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    exacts [main (.inl (.inl (.inl (.inl hx.1)))), main (.inl (.inl (.inl (.inr hx)))),
      main (.inl (.inl (.inr hx))), main (.inl (.inr hx)), main (.inr hx),
      absurd (IsZ.m a b c d T hx) xz]
  | d a b c d T hE =>
    refine .inl ?_
    have main : x ∈ W3.W v q a b c d ∪ D3.Low v q a b c d → TightR v q x i j := fun m =>
      tight_of_six T.nodup (tu_dd H h5 T hE m xh) hi hj ij
    rcases hx with (hx | hx) | hx
    exacts [main (.inl hx.1), main (.inr hx), zs hx]
  | n a b c d T hE =>
    refine .inl ?_
    have main : x ∈ W3.W v q a b c d ∪ N3.Low v q a b c d → TightR v q x i j := fun m =>
      tight_of_six T.nodup (tu_nn H h5 T hE m xh) hi hj ij
    rcases hx with (hx | hx) | hx
    exacts [main (.inl hx.1), main (.inr hx), zs hx]
  | p a b c d T =>
    refine .inl ?_
    have main : x ∈ P3.U v q a b c d ∪ P3.Low v q a b c d → TightR v q x i j := fun m =>
      tight_of_six T.nodup (tu_p H h5 T m xh) hi hj ij
    rcases hx with hx | hx
    exacts [main (.inl hx.1), main (.inr hx)]
  | g a b c d T =>
    have mx : x ∈ PG.Upp v q a b c d ∪ PG.Low v q a b c d := by
      rcases hx with hx | hx
      exacts [.inl hx.1, .inr hx]
    obtain ⟨q1, q2, q3, q4, q5⟩ := tu_g H h5 T mx xh
    have all := all_pairs T.nodup
      (fun i j => TightR v q x i j ∨ ({i, j} : Finset (Fin 5)) = {c, d})
      (fun i j r => r.imp tightR_sym fun e => by rwa [Finset.pair_comm])
      (.inl q1) (.inl q2) (.inl q3) (.inl q4) (.inl q5) (.inr rfl) i j hi hj ij
    rcases all with r | r
    exacts [.inl r, .inr ⟨a, b, c, d, T, r, mx⟩]
  | tail a b c d T =>
    refine .inl ?_
    have main : x ∈ W3.W v q a b c d ∪ N3.Low v q a b c d → TightR v q x i j := fun m =>
      tight_of_six T.nodup (tu_tail H h5 T m xh) hi hj ij
    rcases hx with (hx | hx) | hx
    exacts [main (.inl hx.1), main (.inr hx), absurd (IsZ.tail a b c d T hx) xz]
  | four a b c d T =>
    refine .inl ?_
    have main : x ∈ P3.U v q a b c d ∪ P3.Low v q a b c d → TightR v q x i j := fun m =>
      tight_of_six T.nodup (tu_four H h5 T m xh) hi hj ij
    rcases hx with (hx | hx) | hx
    exacts [main (.inl hx.1), main (.inr hx), absurd (IsZ.four a b c d T hx) xz]
  | fourG a b c d T =>
    refine .inl ?_
    have main : x ∈ FG.Upp4 v q a b c d ∪ PG.Low v q a b c d → TightR v q x i j := fun m =>
      tight_of_six T.nodup (tu_fourG H h5 T m xh) hi hj ij
    rcases hx with (hx | hx) | hx
    exacts [main (.inl hx.1), main (.inr hx), absurd (IsZ.fourG a b c d T hx) xz]

/-- `OpenTight` follows from its G case. -/
theorem openTight_of_G3 (H : Game v) (h5 : H5 v) (O : OpenG3 v) : OpenTight v := by
  intro p q j x y P n xh yh bp gq tight gp gqq gj
  obtain ⟨Kq, Cq, Dq, hx⟩ := P.xm
  obtain ⟨Kp, Cp, Dp, hy⟩ := P.ym
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨pq, pj⟩, qj⟩ := n0
  have qp : q ≠ p := Ne.symm pq
  have e : ({q, p, j} : Finset (Fin 5)) = {p, q, j} := Finset.insert_comm q p {j}
  rcases tight_cut H h5 Dq hx P.xz xh (i := p) (j := j) pq (Ne.symm qj) pj with r | r
  · have t := (r (by rw [e]; exact gq) (by rw [e]; linarith)).1
    have G := held2_of_pieces H h5 Dp.isPieces (Dp.subset hy) yh
    have := G.two q qp
    rw [Finset.pair_comm q p] at t
    linarith
  · obtain ⟨a, b, c, d, T, e', m⟩ := r
    exact O p q j a b c d x y P n T e' m xh yh bp gq tight gp gqq gj

#print axioms tight_cut
#print axioms openTight_of_G3

end VNM.Tops
