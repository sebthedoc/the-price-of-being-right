/- OPENBRIDGE.lean: the open set of potentials (OPENP.lean: Pot psi, Fpsi g M psi) gives cost vectors to which
the game part (OPENC.lean) applies. -/
import OPENC
import OPENP

set_option linter.all false

namespace OPEN

open Set Real Finset Filter Exit

variable {m M : ℕ} {A : ℝ} {g : ℝ → ℝ} {ψ : (Fin (m+1) → ℝ) → ℝ}

/-- the cost vector of Phi0 + psi is within 1/200 of F0 -/
lemma Pot.close (h : Pot ψ) (M0 : 0 < M) (i : Fin (m+1)) (c : Fin (m+1) → ℕ) (hc : ∑ k, c k = M) :
    |Fpsi g M ψ i c - F0 g M i c| ≤ 1/200 := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have mem : (fun k => (c k : ℝ)/M) ∈ stdSimplex ℝ (Fin (m+1)) := by
    refine ⟨fun k => by positivity, ?_⟩
    rw [← sum_div, ← Nat.cast_sum, hc, div_self Mr.ne']
  have e : Fpsi g M ψ i c - F0 g M i c = gmz ψ (fun k => (c k : ℝ)/M) i := by
    unfold Fpsi F0; ring
  rw [e]
  exact (h.small _ mem i).le

/-- Theorem O (a)-(c) for the potentials Phi0 + psi, psi in the open set -/
theorem theoremO_potential (m : ℕ) (m0 : 0 < m) (A : ℝ) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) (LT : LemmaT m A) :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M → ∀ (g : ℝ → ℝ) (ψ : (Fin (m+1) → ℝ) → ℝ), Base A g → Pot ψ →
      (∃ v : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc (Fpsi g M ψ)) (1/m) v) ∧
      ∀ v : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc (Fpsi g M ψ)) (1/m) v →
        (∀ v' : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc (Fpsi g M ψ)) (1/m) v' →
          ∀ i x, ∀ t ∈ Set.Icc (0:ℝ) (1/m), v i x t = v' i x t) ∧
        (∀ (x : Cfg m M) (i : Fin (M+1)), x i = 0 → Spread A x → ∀ l, l ≠ 0 →
          19/10 ≤ v i x (1/m) - v i (Function.update x i l) (1/m)) ∧
        (∀ x0 : Cfg m M, Spread A x0 →
          (∃ p : Cfg m M → ℝ → ℝ, (∀ x, p x 0 = if x = x0 then 1 else 0) ∧ COUNT.Master (1/m) v p) ∧
          ∀ p : Cfg m M → ℝ → ℝ, (∀ x, p x 0 = if x = x0 then 1 else 0) → COUNT.Master (1/m) v p →
            (∀ x, ∀ τ ∈ Set.Icc (0:ℝ) (1/m), 0 ≤ p x τ) ∧ (∑ x, p x (1/m) = 1) ∧
            1 - 2 * exp (-(14 * ((m:ℝ)+1) * M / A))
              ≤ ∑ x ∈ univ.filter (fun x : Cfg m M => (cnt x 0 : ℝ) < M/(2*A)), p x (1/m)) := by
  obtain ⟨M0, h⟩ := theoremO_game m m0 A hA LT
  refine ⟨max M0 1, fun M hM g ψ base pot => ?_⟩
  exact h M (le_trans (le_max_left _ _) hM) g _ base
    (fun i c hc => pot.close (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hM)) i c hc)

end OPEN

#print axioms OPEN.theoremO_potential
