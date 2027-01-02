import Join

/-! # From the joined box theorem to `Hotelling.Certificate`

What remains as hypotheses here: the symmetric equilibrium on the path (`hon`) and the deviations in the
four stretches that the boxes leave out (`hW0`, `hW1`, `hW2` = changes of type, `hC` = the window around
the location itself).  `hDM` (Dasgupta-Maskin) enters only in `Hotelling.exists_spe_of_certificate`. -/

open IA Cert Hotelling MeasureTheory Set

namespace Run

/-- The deviator stretch `[a, b]` (in units of `1/S`) has price equilibria paying at most `v`. -/
def Covered (a b : Int) (x v : ℝ) : Prop :=
  ∀ y : ℝ, ((a : Int) : ℝ) / S ≤ y → y ≤ ((b : Int) : ℝ) / S →
    ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β ≤ v

lemma subgame_of_priceEq {y x : ℝ} (h : y + x ≤ 1) {α β : Measure ℝ}
    (he : PriceEq y x (1 - y - x) α β) :
    SubgameEq y x α β ∧ profit y x α β = value y (1 - y - x) α β := by
  have e1 : own y x = y := by unfold own; rw [if_pos h]
  have e2 : own x y = x := by unfold own; rw [if_pos (by linarith)]
  have e3 : gap y x = 1 - y - x := by unfold gap; rw [abs_of_nonneg (by linarith)]
  unfold SubgameEq profit
  rw [e1, e2, e3]
  exact ⟨he, rfl⟩

lemma certificate_of_windows (x : ℝ)
    (hx : x ∈ Icc (269460244208 / 10 ^ 12 : ℝ) (269460246208 / 10 ^ 12))
    (hon : ∃ μ : Measure ℝ, SubgameEq x x μ μ ∧ estar ≤ profit x x μ μ ∧
      Covered 69401154241976 69403118937310 x (profit x x μ μ) ∧
      Covered 75547883749144 76138981200232 x (profit x x μ μ) ∧
      Covered 126537309404510 126539240322846 x (profit x x μ μ) ∧
      Covered 144401453756674 144403348083263 x (profit x x μ μ)) :
    Certificate x := by
  obtain ⟨μ, hμ, hE, hW0, hC, hW1, hW2⟩ := hon
  have hest : (493 : ℝ) / 1000 ≤ estar := by unfold estar; norm_num
  refine ⟨μ, hμ, le_trans hest hE, fun y hy => ?_⟩
  have hxb : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S := by
    have h1 := hx.1; have h2 := hx.2
    have hS : (S : ℝ) = 281474976710656 := by norm_num [S]
    rw [hS, abs_le]
    push_cast
    constructor <;> (norm_num at h1 h2 ⊢; linarith)
  have hyx : y + x ≤ 1 := by
    have h2 := hy.2; have h3 := hx.2; norm_num at h2 h3; linarith
  have glob : ∀ (_ : (((53480245575024 : Int) : ℝ) / S ≤ y ∧ y ≤ ((69401154241976 : Int) : ℝ) / S) ∨
      (((69403118937310 : Int) : ℝ) / S ≤ y ∧ y ≤ ((75547883749144 : Int) : ℝ) / S) ∨
      (((76138981200232 : Int) : ℝ) / S ≤ y ∧ y ≤ ((126537309404510 : Int) : ℝ) / S) ∨
      (((126539240322846 : Int) : ℝ) / S ≤ y ∧ y ≤ ((144401453756674 : Int) : ℝ) / S) ∨
      (((144403348083263 : Int) : ℝ) / S ≤ y ∧ y ≤ ((187180859512589 : Int) : ℝ) / S)),
      ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β ≤ profit x x μ μ := by
    intro h
    obtain ⟨α, β, he, hv⟩ := Run.global y x h hxb
    obtain ⟨h1, h2⟩ := subgame_of_priceEq hyx he
    exact ⟨α, β, h1, by rw [h2]; exact le_trans hv hE⟩
  have lo : ((53480245575024 : Int) : ℝ) / S ≤ y := by
    refine le_trans ?_ hy.1.le; norm_num [S]
  have hi : y ≤ ((187180859512589 : Int) : ℝ) / S := by
    refine le_trans hy.2.le ?_; norm_num [S]
  rcases le_or_gt y (((69401154241976 : Int) : ℝ) / S) with c0 | c0
  · exact glob (Or.inl ⟨lo, c0⟩)
  rcases le_or_gt y (((69403118937310 : Int) : ℝ) / S) with c1 | c1
  · exact hW0 y c0.le c1
  rcases le_or_gt y (((75547883749144 : Int) : ℝ) / S) with c2 | c2
  · exact glob (Or.inr (Or.inl ⟨c1.le, c2⟩))
  rcases le_or_gt y (((76138981200232 : Int) : ℝ) / S) with c3 | c3
  · exact hC y c2.le c3
  rcases le_or_gt y (((126537309404510 : Int) : ℝ) / S) with c4 | c4
  · exact glob (Or.inr (Or.inr (Or.inl ⟨c3.le, c4⟩)))
  rcases le_or_gt y (((126539240322846 : Int) : ℝ) / S) with c5 | c5
  · exact hW1 y c4.le c5
  rcases le_or_gt y (((144401453756674 : Int) : ℝ) / S) with c6 | c6
  · exact glob (Or.inr (Or.inr (Or.inr (Or.inl ⟨c5.le, c6⟩))))
  rcases le_or_gt y (((144403348083263 : Int) : ℝ) / S) with c7 | c7
  · exact hW2 y c6.le c7
  · exact glob (Or.inr (Or.inr (Or.inr (Or.inr ⟨c7.le, hi⟩))))

end Run

#print axioms Run.certificate_of_windows
