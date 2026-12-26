import Mathlib

/-!
# Exact Rational Counterexample to Positive Jacobian Sign for Anthropelos & Kardaras (2017)

Paper: Michail Anthropelos and Constantinos Kardaras, "Equilibrium in Risk-Sharing Games",
arXiv:1412.4208v3 (8 Jul 2016), Finance and Stochastics 21(3):815-865 (2017), Sec. 3.4, p. 27.

This file certifies an exact rational, ℤ₂-symmetric 4-agent, 3-state feasible Nash risk-sharing
equilibrium `(delta, q, C)` satisfying:
1. `delta i > 0` and `∑ i, delta i = 1`,
2. `q w > 0` and `∑ w, q w = 1`,
3. `C i w > -deltaNeg i` (strict interior feasibility),
4. `∑ i, C i w = 0` (market clearing in every state),
5. `∑ w, q w * C i w = 0` (exact Nash equilibrium condition `E_q[C_i] = 0`),
6. `∑ i, J i j = 0` (so the exact Jacobian `J = dF/dz` preserves `Δ₄`),
7. `det(J|_{Δ₄}) = det(Jr) < 0` (exact negative restricted Jacobian determinant,
   opposite to the `+1` index of the no-trade equilibrium and the global degree `+1` of `F`).

Note: In companion 60-digit `mpmath` verification (see `REPORT.md` and `PROOF_AK.md`),
this exact game possesses three distinct verified Nash equilibria `z⁽¹⁾, z⁽²⁾, z⁽³⁾ ∈ Δ₄`
with Poincaré–Hopf indices `-1, +1, +1` (summing to `+1`).
-/

namespace AKUniq

/-- Risk tolerances `δ = (1/100, 1/100, 97/100, 1/100)`. -/
def delta : Fin 4 → ℚ
  | 0 => 1 / 100
  | 1 => 1 / 100
  | 2 => 97 / 100
  | 3 => 1 / 100

/-- Complementary risk tolerance `δ_{-i} = (∑ j, δ_j) - δ_i`. -/
def deltaNeg (i : Fin 4) : ℚ := (∑ j : Fin 4, delta j) - delta i

/-- Equilibrium pricing measure `q = (8499/25000, 16501/50000, 16501/50000)`. -/
def q : Fin 3 → ℚ
  | 0 => 8499 / 25000
  | 1 => 16501 / 50000
  | 2 => 16501 / 50000

/-- Exact equilibrium allocation `C i w` for agent `i ∈ Fin 4` in state `w ∈ Fin 3`. -/
def C : Fin 4 → Fin 3 → ℚ
  | 0, 0 => 379533 / 283300
  | 0, 1 => -1138599 / 1650100
  | 0, 2 => -1138599 / 1650100
  | 1, 0 => -197967 / 283300
  | 1, 1 => -1623699 / 1650100
  | 1, 2 => 2811501 / 1650100
  | 2, 0 => 16401 / 283300
  | 2, 1 => -49203 / 1650100
  | 2, 2 => -49203 / 1650100
  | 3, 0 => -197967 / 283300
  | 3, 1 => 2811501 / 1650100
  | 3, 2 => -1623699 / 1650100

/-- Weight `b i w = (C i w + δ_{-i}) / (C i w + ∑ δ)`. -/
def b (i : Fin 4) (w : Fin 3) : ℚ :=
  (C i w + deltaNeg i) / (C i w + ∑ j : Fin 4, delta j)

/-- Denominator `S w = ∑ i, δ_i * b i w`. -/
def S (w : Fin 3) : ℚ := ∑ i : Fin 4, delta i * b i w

/-- Exact equilibrium Jacobian `J = dF/dz` of `F_i(z) = E_{Q(z)}[C_i(z)]`. -/
def J (i j : Fin 4) : ℚ :=
  (if i = j then ∑ w : Fin 3, q w * b i w else 0) +
  ∑ w : Fin 3, q w * (C i w - delta i * b i w) * b j w / S w

/-- Restriction of `J` to `Δ₄` in basis `e₀ - e₃, e₁ - e₃, e₂ - e₃`. -/
def Jr : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => J i.castSucc j.castSucc - J i.castSucc 3

lemma delta_pos : ∀ i : Fin 4, 0 < delta i := by
  intro i; fin_cases i <;> norm_num [delta]

lemma delta_sum : ∑ i : Fin 4, delta i = 1 := by
  norm_num [Fin.sum_univ_four, delta]

lemma q_pos : ∀ w : Fin 3, 0 < q w := by
  intro w; fin_cases w <;> norm_num [q]

lemma q_sum : ∑ w : Fin 3, q w = 1 := by
  norm_num [Fin.sum_univ_three, q]

lemma feasible_pos : ∀ (i : Fin 4) (w : Fin 3), 0 < C i w + deltaNeg i := by
  intro i w; fin_cases i <;> fin_cases w <;> norm_num [C, deltaNeg, delta, Fin.sum_univ_four]

lemma market_clearing : ∀ w : Fin 3, ∑ i : Fin 4, C i w = 0 := by
  intro w; fin_cases w <;> norm_num [Fin.sum_univ_four, C]

lemma zero_mean_eq : ∀ i : Fin 4, ∑ w : Fin 3, q w * C i w = 0 := by
  intro i; fin_cases i <;> norm_num [Fin.sum_univ_three, q, C]

lemma S_pos : ∀ w : Fin 3, 0 < S w := by
  intro w; fin_cases w <;> norm_num [S, b, deltaNeg, delta_sum, delta, C, Fin.sum_univ_four]

lemma z2_symmetry : C 1 1 = C 3 2 ∧ C 1 2 = C 3 1 ∧ C 0 1 = C 0 2 ∧ q 1 = q 2 := by
  norm_num [C, q]

lemma jacobian_col_sum : ∀ j : Fin 4, ∑ i : Fin 4, J i j = 0 := by
  intro j
  fin_cases j <;> norm_num [J, S, b, deltaNeg, delta_sum, delta, q, C,
    Fin.sum_univ_four, Fin.sum_univ_three]

lemma det_Jr_exact :
    Jr.det =
      -4667750524254090811827162965432029221500097895409245949792961 /
       316869068314767284026947521173688069925006386679555597385825 := by
  rw [Matrix.det_fin_three]
  norm_num [Jr, J, S, b, deltaNeg, delta_sum, delta, q, C,
    Fin.sum_univ_four, Fin.sum_univ_three]

lemma det_Jr_neg : Jr.det < 0 := by
  rw [det_Jr_exact]
  norm_num

/-- Headline certification: an exact rational feasible 4-agent, 3-state Nash equilibrium
    with strictly negative restricted Jacobian determinant on `Δ₄`. -/
theorem ak_4agent_3state_counterexample_jac_neg :
    (∀ i, 0 < delta i) ∧
    (∑ i, delta i = 1) ∧
    (∀ w, 0 < q w) ∧
    (∑ w, q w = 1) ∧
    (∀ i w, 0 < C i w + deltaNeg i) ∧
    (∀ w, ∑ i, C i w = 0) ∧
    (∀ i, ∑ w, q w * C i w = 0) ∧
    (∀ j, ∑ i, J i j = 0) ∧
    Jr.det < 0 :=
  ⟨delta_pos, delta_sum, q_pos, q_sum, feasible_pos,
   market_clearing, zero_mean_eq, jacobian_col_sum, det_Jr_neg⟩

end AKUniq
