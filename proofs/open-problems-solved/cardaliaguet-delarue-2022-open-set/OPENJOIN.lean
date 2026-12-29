/- OPENJOIN.lean: OPENC (game part of Theorem O) joined with Lemma T (OPENT.lean): no hypothesis
on the players in the targets is left. -/
import OPENC
import OPENT

set_option linter.all false

namespace OPEN

open Set Real Finset Filter Exit
open scoped Topology NNReal

theorem lemmaT_holds {m : ℕ} (m0 : 0 < m) {A : ℝ} (A2 : 2 ≤ A) : LemmaT m A := fun δ δ0 => by
  filter_upwards [lemmaT m0 A2 δ0] with M h g F D v hv X hX
  exact fun j G hG x xj hx t ht => h g F D v hv X hX j G hG x xj hx t ht

/-- **Theorem O (a)-(c)** without hypotheses -/
theorem theoremO_games (m : ℕ) (m0 : 0 < m) (A : ℝ) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M → ∀ (g : ℝ → ℝ) (F : Fin (m+1) → (Fin (m+1) → ℕ) → ℝ), Base A g →
      (∀ i c, ∑ k, c k = M → |F i c - F0 g M i c| ≤ 1/200) →
      (∃ v : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc F) (1/m) v) ∧
      ∀ v : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc F) (1/m) v →
        (∀ v' : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc F) (1/m) v' →
          ∀ i x, ∀ t ∈ Set.Icc (0:ℝ) (1/m), v i x t = v' i x t) ∧
        (∀ (x : Cfg m M) (i : Fin (M+1)), x i = 0 → Spread A x → ∀ l, l ≠ 0 →
          19/10 ≤ v i x (1/m) - v i (Function.update x i l) (1/m)) ∧
        (∀ x0 : Cfg m M, Spread A x0 →
          (∃ p : Cfg m M → ℝ → ℝ, (∀ x, p x 0 = if x = x0 then 1 else 0) ∧ COUNT.Master (1/m) v p) ∧
          ∀ p : Cfg m M → ℝ → ℝ, (∀ x, p x 0 = if x = x0 then 1 else 0) → COUNT.Master (1/m) v p →
            (∀ x, ∀ τ ∈ Set.Icc (0:ℝ) (1/m), 0 ≤ p x τ) ∧ (∑ x, p x (1/m) = 1) ∧
            1 - 2 * exp (-(14 * ((m:ℝ)+1) * M / A))
              ≤ ∑ x ∈ univ.filter (fun x : Cfg m M => (cnt x 0 : ℝ) < M/(2*A)), p x (1/m)) :=
  theoremO_game m m0 A hA (lemmaT_holds m0 (by linarith [A_big hA]))

end OPEN

#print axioms OPEN.lemmaT_holds
#print axioms OPEN.theoremO_games
