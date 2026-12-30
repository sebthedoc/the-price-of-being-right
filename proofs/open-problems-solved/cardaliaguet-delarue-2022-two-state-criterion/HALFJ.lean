/- HALFJ.lean: HALF.lean with its hypothesis Lemma12ii discharged by L21's L12.lemma12ii (L12B.lean). -/
import HALF
import L12B

set_option linter.all false

namespace HALF

open Set Real Finset MeasureTheory Filter Exit
open scoped Topology NNReal

variable {g g' : ℝ → ℝ} {β S : ℝ}

theorem lemma12ii_holds (d : FIN.Data g g') (β0 : 0 ≤ β) : Lemma12ii β g g' :=
  fun _ _ s0 x10 x11 R _ e0 => L12.lemma12ii d β0 s0 x10 x11 R e0

/-- **Theorem 1 (b) of MAIN9.md for beta = 0 or beta >= 1/2**, finite system, no hypothesis on the planner's side -/
theorem theorem1b_high (d : FIN.Data g g') (hβ : β = 0 ∨ 1/2 ≤ β) {t0 t2 x0 y1 y2 : ℝ} (a0 : 0 < t0) (x00 : 0 < x0)
    (x01 : x0 < 1) (m1 : PLAN.IsMin g t0 x0 y1) (m2 : PLAN.IsMin g t0 x0 y2) (ne : y1 ≠ y2) (tt : t0 < t2)
    (t2S : t2 ≤ S) (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) (V W : ℕ → ℕ → ℝ → ℝ)
    (sys : ∀ n, FIN.Sys β S g (M n) (V n) (W n)) :
    ¬ Tendsto (fun n => ∫ t in t0..t2, ∫ x in (0:ℝ)..1, |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x|)
      atTop (𝓝 0) :=
  no_convergence (fun h => lemma12ii_holds d (by rw [h]; norm_num)) d hβ a0 x00 x01 m1 m2 ne tt t2S M Mlim V W sys

/-- the same for the game with M_n + 1 players -/
theorem theorem1b_high_game (d : FIN.Data g g') (hβ : β = 0 ∨ 1/2 ≤ β) {T t0 t2 x0 y1 y2 : ℝ} (a0 : 0 < t0)
    (x00 : 0 < x0) (x01 : x0 < 1) (m1 : PLAN.IsMin g t0 x0 y1) (m2 : PLAN.IsMin g t0 x0 y2) (ne : y1 ≠ y2)
    (tt : t0 < t2) (t2T : t2 ≤ T) (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) :
    (∀ n, ∃ v : Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ, NashSysG (FIN.tsplit β g (M n)) T v) ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) →
      ¬ Tendsto (fun n => ∫ t in t0..t2, ∫ x in (0:ℝ)..1,
          |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) atTop (𝓝 0) :=
  no_convergence_game (fun h => lemma12ii_holds d (by rw [h]; norm_num)) d hβ a0 x00 x01 m1 m2 ne tt t2T M Mlim

end HALF

#print axioms HALF.theorem1b_high
#print axioms HALF.theorem1b_high_game
