import FourG5
import OwnG5

/-!
# Own-piece stability of the four-cycle pieces with `E_hcd > 0` (41.5.2)

The upper pieces `U, G1, G2, G3c, F, G4` and the lower pieces of a four-cycle player are pieces of
type P in the cut game (`v(hcd)` lowered to excess zero), so `ownPG` and `ownPG_four` apply.
Covered: every coalition except `{h, c, d}` (41.5.1 is not in this file).
-/

namespace VNM.Tops
namespace FG

variable {v : Finset (Fin 5) → ℝ} {h a b c d : Fin 5}

/-- The upper pieces of the four-cycle are upper pieces of type P in the cut game. -/
theorem upp4_sub (H : Game v) (T : FourG v h a b c d) :
    Upp4 v h a b c d ⊆ PG.Upp (cut v h c d) h a b c d := by
  rintro x ⟨hx, k, al, be, ga, de, I, e0, e1, e2, e3, e4⟩
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, -⟩ := n0
  have p : ∀ j : Fin 5, h ≠ j → cut v h c d {h, j} = v {h, j} := fun j q => cut_pair n q
  obtain ⟨x1, x2, x3⟩ := cut_exs H T
  refine ⟨(cut_imp (v := v) T).symm ▸ hx, k, al, be, ga, de, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [x1, x2, x3, cut_ex_cd H T]
    have rp := T.bcd
    rcases I with I | I
    · obtain ⟨k0, a0, b0, c0, d0, s, I⟩ := I
      refine ⟨k0, a0, b0, c0, d0, s, ?_⟩
      rcases I with I | ⟨ks, I | I | ⟨g1, g2, g3, g4⟩ | I⟩
      · exact Or.inl I
      · exact Or.inr ⟨ks, Or.inl I⟩
      · exact Or.inr ⟨ks, Or.inr (Or.inl I)⟩
      · exact Or.inr ⟨ks, Or.inr (Or.inr (Or.inl ⟨g1, g2, g3, by linarith⟩))⟩
      · exact Or.inr ⟨ks, Or.inr (Or.inr (Or.inr I))⟩
    · obtain ⟨k0, ks, g0, g2, ge, ea, eb, ed⟩ := I
      have := T.le1
      refine ⟨k0, by linarith, by linarith, g0, by linarith, by linarith, Or.inr ⟨ks,
        Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩))⟩⟩
  all_goals (rw [cut_lv H T]; try rw [p _ (by assumption)])
  all_goals assumption

/-- 41.5.2: no core point or piece dominates a piece through a coalition other than `hcd`. -/
theorem ownFour (H : Game v) (T : FourG v h a b c d) :
    ∀ x ∈ VNM.core v ∪ (Upp4 v h a b c d ∪ PG.Low v h a b c d),
      ∀ y ∈ Upp4 v h a b c d ∪ PG.Low v h a b c d, ∀ S : Finset (Fin 5), S ≠ {h, c, d} →
        (S ∈ bads v h ∨ (y h < lv v h ∧ ∃ j, j ≠ h ∧ S = {h, j}) ∨ S.card = 4) →
        ∑ i ∈ S, x i ≤ v S → ¬ ∀ i ∈ S, y i < x i := by
  intro x hx y hy S ne hS le
  have H' := cut_game H T
  have T' := cut_bad H T
  have sub : Upp4 v h a b c d ∪ PG.Low v h a b c d ⊆
      PG.Upp (cut v h c d) h a b c d ∪ PG.Low (cut v h c d) h a b c d := by
    rw [cut_Low H T]
    exact Set.union_subset_union_left _ (upp4_sub H T)
  have xm : x ∈ VNM.core (cut v h c d) ∪
      (PG.Upp (cut v h c d) h a b c d ∪ PG.Low (cut v h c d) h a b c d) := by
    rcases hx with q | q
    · refine Or.inl ⟨(cut_imp (v := v) T).symm ▸ q.1, fun U => ?_⟩
      exact le_trans (cut_le T U) (q.2 U)
    · exact Or.inr (sub q)
  rw [← cut_ne (v := v) ne] at le
  rcases hS with bad | pr | four
  · refine ownPG H' T' x xm y (sub hy) S (Or.inl ?_) le
    rw [bads, Finset.mem_filter] at bad ⊢
    exact ⟨bad.1, (cut_ex H T ne).symm ▸ bad.2⟩
  · refine ownPG H' T' x xm y (sub hy) S (Or.inr ?_) le
    rwa [cut_lv H T]
  · exact ownPG_four H' T' x xm y (sub hy) S four le

end FG
end VNM.Tops

#print axioms VNM.Tops.FG.ownFour
#print axioms VNM.Tops.FG.upp4_sub
