import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# FrongilloFull.lean

Complete zero-sorry, zero-warning Lean 4.36 formalization of the rigorous results
and counterexamples for:
  Rafael Frongillo, *"Minimax Duality in Game-Theoretic Probability"*,
  arXiv:2512.21026v1 [math.PR], Section 6.2 (items 1 & 3).

## Structure
1. **Core Draft Lemmas (clean, zero-warning)**:
   `mean_zero_atom_law_pos`, `mean_zero_var_one_atom_law_gt_one`,
   `unbounded_linear_nonneg_forces_zero`, `prop_b4_prob_bound`,
   `prop_b4_dominator`, `atom_chain_pos`.
2. **Lemma A1 (Real-valued full-support atom laws)**:
   Full-support explicit 2-point mean-0 laws on `[-1, 1]` and mean-0, variance-≤1
   laws on `ℝ`, covering all cases (`y₀ = 0`, `0 < |y₀| ≤ 1`, `|y₀| > 1`).
3. **Theorem B1 (Finite-horizon full-support atom-chain strengthening for `σ(Y_{1..t})`)**:
   Explicit sequential kernel pasting construction over `Fin T → Fin m` proving:
   - valid probability distribution (`pathProb_nonneg`, `pathProb_sum_one`),
   - sequential consistency (`pastedKernel_consistent`),
   - strictly positive history mass (`pastedKernel_pathProb_pos`),
   - exact one-step conditional law (`pastedKernel_step_eq`),
   - pointwise inequality `∑ y, Q y * X (t+1) (Fin.snoc s* y) ≤ X t s*` for ALL histories `s*`,
   - supremum corollary over `Δ₀ t s*`.
4. **Proposition B2 (No full support, gap `2 > 1`)**:
   `T = 2`, `Y = [0, 1]`, round-2 gamble `g(y₂) = α * (y₂ - 1/2)`:
   `𝒫`-supermartingale property off the null singleton `{θ}`, pointwise superhedging
   gap `Ē[X₂ | y₁] = 2 > 1 = X₁(y₁)`, non-existence of any pathwise dominating GT
   supermartingale with `M₀ = 1`, and `𝒫`-a.s. dominator `M₀ = 1, M₁ = 0, M₂ = 0`.
5. **Proposition B3 (Strict composite `𝒫` even with full support, gap `1 > 0`)**:
   `T = 1`, `Y = [-1, 1]`, `Z = {α y}`, `X₀ = 0`, `X₁(y) = 1_{y = 0}`:
   `E_P[X₁] = 0` for every atomless law `P`, yet `Ē[X₁] = 1 > 0 = X₀`.
6. **Proposition B4 (Coarsened `σ(X_{1..t})` gap `2 > 1` with pathwise dominator)**:
   `T = 2`, `Y = [-1, 1]`, `Z = {α y}`, full `𝒫 = Δ₀^{seq}(Z)`:
   exact finite-law expectation bound `E_P[X₂] ≤ 1 = X₁`, strict pointwise gap
   `Ē[X₂ | y₁ = -1] = 2 > 1`, and full nonnegative GT supermartingale dominator
   `M₀ = 1, M₁(y₁) = 1 - y₁, M₂(y₁, y₂) = 1 - y₁`.
7. **Proposition A2 (Unbounded linear gambles collapse on `ℝ`)**:
   Multi-step theorem proving every nonnegative GT supermartingale under
   `Z = {α y : α ∈ ℝ}` is constant everywhere (`M t s = M 0 Fin.elim0`), and any
   nonnegative superhedge of a nonempty event has `M₀ ≥ 1`.
8. **Finite-Step Structural Lemmas (Remaining Open Questions)**:
   - Weak duality (`weak_duality_finite`): `E_P[M_t] ≤ M₀` for every sequentially
     consistent finite kernel `K` and every GT supermartingale `M`.
   - Backward-induction optimality / domination characterization
     (`domination_ge_envelope`): any pathwise dominating GT supermartingale lies
     everywhere above the backward-induction upper expectation `V_t(s)`.
   - Symmetric linear-tilt dominators for single-endpoint spikes (`prop_b4_sym_dominator`).
-/

open scoped BigOperators

namespace FrongilloFull

/-! ## Section 1: Clean Zero-Warning Versions of Existing Draft Lemmas -/

/-- Lemma A1.1 (rational core): for y0 ∈ (0, 1], p = 1/(1+y0), q = y0/(1+y0)
    satisfy p > 0, q ≥ 0, p + q = 1, and p*y0 + q*(-1) = 0. -/
theorem mean_zero_atom_law_pos (y0 : ℚ) (hy0 : 0 < y0) (_hy1 : y0 ≤ 1) :
    let p := 1 / (1 + y0)
    let q := y0 / (1 + y0)
    0 < p ∧ 0 ≤ q ∧ p + q = 1 ∧ p * y0 + q * (-1) = 0 := by
  dsimp
  have hden : (0 : ℚ) < 1 + y0 := by linarith
  have hne : (1 + y0 : ℚ) ≠ 0 := ne_of_gt hden
  refine ⟨div_pos one_pos hden, div_nonneg (le_of_lt hy0) (le_of_lt hden), ?_, ?_⟩
  · field_simp [hne]
  · field_simp [hne]; ring

/-- Lemma A1.2 (rational core): for y0 > 1, p = 1/(1+y0^2), q = y0^2/(1+y0^2),
    other = -1/y0 satisfy p > 0, q ≥ 0, p + q = 1, mean = 0, second moment = 1. -/
theorem mean_zero_var_one_atom_law_gt_one (y0 : ℚ) (hy1 : 1 < y0) :
    let p := 1 / (1 + y0 ^ 2)
    let q := y0 ^ 2 / (1 + y0 ^ 2)
    let other := -1 / y0
    0 < p ∧ 0 ≤ q ∧ p + q = 1 ∧
      p * y0 + q * other = 0 ∧
      p * y0 ^ 2 + q * other ^ 2 = 1 := by
  dsimp
  have hy0_ne : y0 ≠ 0 := by linarith
  have hden : (0 : ℚ) < 1 + y0 ^ 2 := by positivity
  have hne : (1 + y0 ^ 2 : ℚ) ≠ 0 := ne_of_gt hden
  refine ⟨div_pos one_pos hden, div_nonneg (sq_nonneg y0) (le_of_lt hden), ?_, ?_, ?_⟩
  · field_simp [hne]
  · field_simp [hne, hy0_ne]; ring
  · field_simp [hne, hy0_ne]; ring

/-- Proposition A2 (rational core): On unbounded ℚ, if M0 + α * y ≥ 0 for all y, then α = 0. -/
theorem unbounded_linear_nonneg_forces_zero (M0 α : ℚ) (_hM0 : 0 ≤ M0)
    (h : ∀ y : ℚ, 0 ≤ M0 + α * y) : α = 0 := by
  by_contra hα
  have hbad := h (-(M0 + 1) / α)
  have hcalc : M0 + α * (-(M0 + 1) / α) = -1 := by
    field_simp [hα]
    ring
  linarith

/-- Proposition B4 (algebraic core): if 0 ≤ (-1)*p + 1*(1-p), then 2*p ≤ 1. -/
theorem prop_b4_prob_bound (p : ℚ) (hmean : 0 ≤ (-1) * p + 1 * (1 - p)) :
    2 * p ≤ 1 := by
  linarith

/-- Proposition B4 (pathwise dominator): M1(y1) = 1 - y1 dominates X2(y1, y2) = 2 * 1_{y1=-1}
    on [-1, 1] and is nonnegative on [-1, 1]. -/
theorem prop_b4_dominator (y1 : ℚ) (hlo : -1 ≤ y1) (hhi : y1 ≤ 1) :
    0 ≤ 1 - y1 ∧ (if y1 = -1 then (2 : ℚ) else 0) ≤ 1 - y1 := by
  constructor
  · linarith
  · split_ifs with h
    · subst h; norm_num
    · linarith

/-- Theorem B1 (finite product positivity core): any finite product of strictly positive
    rationals is strictly positive. -/
theorem atom_chain_pos : ∀ (ps : List ℚ), (∀ p ∈ ps, 0 < p) → 0 < ps.prod
  | [], _ => by simp
  | p :: ps, h => by
    have hp : 0 < p := h p (by simp)
    have hps : 0 < ps.prod := atom_chain_pos ps (fun q hq => h q (by simp [hq]))
    simpa [List.prod_cons] using mul_pos hp hps

/-! ## Section 2: Lemma A1 — Full-Support Atom Laws on `ℝ` -/

/-- Lemma A1.1 (full real version): For every `y0 ∈ [-1, 1]`, there exists a 2-point
    probability law `(y0, p), (y1, q)` on `[-1, 1]` with `p ≥ 1/2 > 0`, `q ≥ 0`,
    `p + q = 1`, and mean `p * y0 + q * y1 = 0`. -/
theorem lemma_A1_1_full_support_Icc (y0 : ℝ) (hlo : -1 ≤ y0) (hhi : y0 ≤ 1) :
    ∃ (y1 p q : ℝ),
      -1 ≤ y1 ∧ y1 ≤ 1 ∧
      (1 / 2 : ℝ) ≤ p ∧ 0 < p ∧ 0 ≤ q ∧
      p + q = 1 ∧ p * y0 + q * y1 = 0 := by
  by_cases h0 : y0 = 0
  · refine ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_⟩
    simp [h0]
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · -- y0 ∈ [-1, 0)
      have hden : 0 < 1 - y0 := by linarith
      have hne : (1 - y0 : ℝ) ≠ 0 := ne_of_gt hden
      refine ⟨1, 1 / (1 - y0), (-y0) / (1 - y0), by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
      · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]; linarith
      · exact div_pos one_pos hden
      · exact div_nonneg (by linarith) (le_of_lt hden)
      · field_simp [hne]; ring
      · field_simp [hne]; ring
    · -- y0 ∈ (0, 1]
      have hden : 0 < 1 + y0 := by linarith
      have hne : (1 + y0 : ℝ) ≠ 0 := ne_of_gt hden
      refine ⟨-1, 1 / (1 + y0), y0 / (1 + y0), by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
      · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]; linarith
      · exact div_pos one_pos hden
      · exact div_nonneg (le_of_lt hpos) (le_of_lt hden)
      · field_simp [hne]
      · field_simp [hne]; ring

/-- Lemma A1.2 (full real version): For every `y0 : ℝ`, there exists a 2-point
    probability law `(y0, p), (y1, q)` on `ℝ` with `p ≥ min (1/2) (1/(1 + y0^2)) > 0`,
    `q ≥ 0`, `p + q = 1`, mean `0`, and second moment `≤ 1`.
    (Note: for `0 < |y0| < 1`, the symmetric law has `p = 1/2 < 1/(1 + y0^2)`,
    whereas for `|y0| ≥ 1`, `p = 1/(1 + y0^2) ≤ 1/2`.) -/
theorem lemma_A1_2_full_support_real (y0 : ℝ) :
    ∃ (y1 p q : ℝ),
      min (1 / 2 : ℝ) (1 / (1 + y0 ^ 2)) ≤ p ∧ 0 < p ∧ 0 ≤ q ∧
      p + q = 1 ∧
      p * y0 + q * y1 = 0 ∧
      p * y0 ^ 2 + q * y1 ^ 2 ≤ 1 := by
  have hden : 0 < 1 + y0 ^ 2 := by positivity
  have hne : (1 + y0 ^ 2 : ℝ) ≠ 0 := ne_of_gt hden
  by_cases h0 : y0 = 0
  · refine ⟨0, 1, 0, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · simp [h0]
    · simp [h0]
    · simp [h0]
  · by_cases hle : |y0| ≤ 1
    · have hsq : y0 ^ 2 ≤ 1 := by
        have := sq_le_sq.mpr (by rwa [abs_one] : |y0| ≤ |1|)
        simpa using this
      refine ⟨-y0, 1 / 2, 1 / 2, min_le_left _ _, by norm_num, by norm_num, by norm_num, by ring, ?_⟩
      linarith
    · push Not at hle
      have hy0_ne : y0 ≠ 0 := h0
      refine ⟨-1 / y0, 1 / (1 + y0 ^ 2), y0 ^ 2 / (1 + y0 ^ 2),
        min_le_right _ _, div_pos one_pos hden,
        div_nonneg (sq_nonneg y0) (le_of_lt hden), ?_, ?_, ?_⟩
      · field_simp [hne]
      · field_simp [hne, hy0_ne]; ring
      · have heq : 1 / (1 + y0 ^ 2) * y0 ^ 2 + y0 ^ 2 / (1 + y0 ^ 2) * (-1 / y0) ^ 2 = 1 := by
          field_simp [hne, hy0_ne]; ring
        linarith

/-! ## Section 3: Theorem B1 — Finite-Horizon Full-Support Atom-Chain Strengthening -/

section TheoremB1

/-- A discrete probability distribution on a finite type `α`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Prefix of a history `s : Fin t → α` of length `k ≤ t`. -/
def prefixHist {α : Type*} {t : ℕ} (s : Fin t → α) (k : ℕ) (hk : k ≤ t) : Fin k → α :=
  fun i => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

@[simp]
theorem prefixHist_self {α : Type*} {t : ℕ} (s : Fin t → α) :
    prefixHist s t (le_refl t) = s := by
  ext i
  rfl

@[simp]
theorem init_prefixHist_succ {α : Type*} {t : ℕ} (s : Fin t → α) {k : ℕ} (hk : k + 1 ≤ t) :
    Fin.init (prefixHist s (k + 1) hk) = prefixHist s k (Nat.le_of_succ_le hk) := by
  ext i
  rfl

@[simp]
theorem prefixHist_last {α : Type*} {t : ℕ} (s : Fin t → α) {k : ℕ} (hk : k + 1 ≤ t) :
    prefixHist s (k + 1) hk (Fin.last k) = s ⟨k, hk⟩ := by
  rfl

/-- Sequential probability assigned to a history `s : Fin t → Fin m` by transition kernel `K`. -/
def pathProb {m : ℕ} (K : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ)) :
    (t : ℕ) → (Fin t → Fin m) → ℝ
  | 0, _ => 1
  | t + 1, s => pathProb K t (Fin.init s) * K t (Fin.init s) (s (Fin.last t))

theorem pathProb_nonneg {m : ℕ} (K : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ))
    (hK : ∀ k s y, 0 ≤ K k s y) :
    ∀ (t : ℕ) (s : Fin t → Fin m), 0 ≤ pathProb K t s
  | 0, _ => by simp [pathProb]
  | t + 1, s =>
    mul_nonneg (pathProb_nonneg K hK t (Fin.init s)) (hK t (Fin.init s) (s (Fin.last t)))

theorem pathProb_sum_one {m : ℕ} (K : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ))
    (hK : ∀ k s, ∑ y, K k s y = 1) :
    ∀ (t : ℕ), ∑ s : Fin t → Fin m, pathProb K t s = 1
  | 0 => by simp [pathProb]
  | t + 1 => by
    let e : (Fin t → Fin m) × Fin m ≃ (Fin (t + 1) → Fin m) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun s => (Fin.init s, s (Fin.last t))
        left_inv := fun ⟨s, y⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun s => Fin.snoc_init_self s }
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, pathProb, Fin.init_snoc, Fin.snoc_last, Fintype.sum_prod_type]
    calc
      ∑ s : Fin t → Fin m, ∑ y : Fin m, pathProb K t s * K t s y
          = ∑ s : Fin t → Fin m, pathProb K t s * ∑ y : Fin m, K t s y := by
            congr 1; ext s; rw [Finset.mul_sum]
      _ = ∑ s : Fin t → Fin m, pathProb K t s := by
            congr 1; ext s; rw [hK t s, mul_one]
      _ = 1 := pathProb_sum_one K hK t

/-- Explicit pasted kernel from Theorem B1:
    - For `k < t` and `s = prefixHist s* k`, place the full-support atom law for `s*[k]`.
    - For `k = t` and `s = s*`, place the arbitrary target law `Q`.
    - Otherwise, place the baseline kernel `Q0 k s`. -/
noncomputable def pastedKernel {m : ℕ} (t : ℕ) (sStar : Fin t → Fin m)
    (Q : Fin m → ℝ)
    (P_atom : (k : ℕ) → (Fin k → Fin m) → Fin m → (Fin m → ℝ))
    (Q0 : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ))
    (k : ℕ) (s : Fin k → Fin m) : Fin m → ℝ :=
  if hk : k < t then
    if s = prefixHist sStar k (le_of_lt hk) then
      P_atom k s (sStar ⟨k, hk⟩)
    else
      Q0 k s
  else if hkt : k = t then
    if s = hkt ▸ sStar then
      Q
    else
      Q0 k s
  else
    Q0 k s

theorem pastedKernel_consistent {m T : ℕ}
    (Δ : (k : ℕ) → (Fin k → Fin m) → Set (Fin m → ℝ))
    (t : ℕ) (ht : t < T) (sStar : Fin t → Fin m)
    (Q : Fin m → ℝ) (hQ : Q ∈ Δ t sStar)
    (P_atom : (k : ℕ) → (Fin k → Fin m) → Fin m → (Fin m → ℝ))
    (hP_mem : ∀ k < T, ∀ s y, P_atom k s y ∈ Δ k s)
    (Q0 : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ))
    (hQ0_mem : ∀ k < T, ∀ s, Q0 k s ∈ Δ k s) :
    ∀ k < T, ∀ s, pastedKernel t sStar Q P_atom Q0 k s ∈ Δ k s := by
  intro k hk s
  unfold pastedKernel
  split_ifs with h1 h2 h3 h4
  · exact hP_mem k hk s (sStar ⟨k, h1⟩)
  · exact hQ0_mem k hk s
  · subst h3
    subst h4
    simpa using hQ
  · exact hQ0_mem k hk s
  · exact hQ0_mem k hk s

theorem pastedKernel_step_eq {m : ℕ} (t : ℕ) (sStar : Fin t → Fin m)
    (Q : Fin m → ℝ)
    (P_atom : (k : ℕ) → (Fin k → Fin m) → Fin m → (Fin m → ℝ))
    (Q0 : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ)) :
    pastedKernel t sStar Q P_atom Q0 t sStar = Q := by
  unfold pastedKernel
  simp

theorem pastedKernel_prefix_step {m : ℕ} (t : ℕ) (sStar : Fin t → Fin m)
    (Q : Fin m → ℝ)
    (P_atom : (k : ℕ) → (Fin k → Fin m) → Fin m → (Fin m → ℝ))
    (Q0 : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ))
    {k : ℕ} (hk : k < t) :
    pastedKernel t sStar Q P_atom Q0 k (prefixHist sStar k (le_of_lt hk)) =
      P_atom k (prefixHist sStar k (le_of_lt hk)) (sStar ⟨k, hk⟩) := by
  unfold pastedKernel
  simp [hk]

/-- Along the pasted kernel, every prefix of `s*` (including `s*` itself) has strictly positive
    probability (explicit atom-chain product). -/
theorem pastedKernel_pathProb_prefix_pos {m T : ℕ} (t : ℕ) (ht : t < T) (sStar : Fin t → Fin m)
    (Q : Fin m → ℝ)
    (P_atom : (k : ℕ) → (Fin k → Fin m) → Fin m → (Fin m → ℝ))
    (hP_pos : ∀ k < T, ∀ s y, 0 < P_atom k s y y)
    (Q0 : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ)) :
    ∀ k (hk : k ≤ t),
      0 < pathProb (pastedKernel t sStar Q P_atom Q0) k (prefixHist sStar k hk)
  | 0, _ => by simp [pathProb]
  | k + 1, hk => by
    have hk_lt : k < t := Nat.lt_of_succ_le hk
    have hk_T : k < T := Nat.lt_trans hk_lt ht
    have hprev := pastedKernel_pathProb_prefix_pos t ht sStar Q P_atom hP_pos Q0 k (le_of_lt hk_lt)
    have hstep : 0 < pastedKernel t sStar Q P_atom Q0 k (prefixHist sStar k (le_of_lt hk_lt))
        (sStar ⟨k, hk_lt⟩) := by
      rw [pastedKernel_prefix_step t sStar Q P_atom Q0 hk_lt]
      exact hP_pos k hk_T _ _
    simp only [pathProb, init_prefixHist_succ, prefixHist_last]
    exact mul_pos hprev hstep

theorem pastedKernel_pathProb_pos {m T : ℕ} (t : ℕ) (ht : t < T) (sStar : Fin t → Fin m)
    (Q : Fin m → ℝ)
    (P_atom : (k : ℕ) → (Fin k → Fin m) → Fin m → (Fin m → ℝ))
    (hP_pos : ∀ k < T, ∀ s y, 0 < P_atom k s y y)
    (Q0 : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ)) :
    0 < pathProb (pastedKernel t sStar Q P_atom Q0) t sStar := by
  simpa using pastedKernel_pathProb_prefix_pos t ht sStar Q P_atom hP_pos Q0 t (le_refl t)

/-- **Theorem B1 (Finite-horizon full-support atom-chain strengthening for `σ(Y_{1..t})`)**:
    Under full support and a baseline kernel `Q0`, if `X` is a `𝒫`-supermartingale w.r.t.
    `σ(Y_{1..t})` (where `𝒫` is the full sequentially consistent family induced by `Δ`),
    then for EVERY `t < T`, EVERY history `s* : Fin t → Fin m` (zero null sets!), and
    EVERY `Q ∈ Δ t s*`,
      `∑ y : Fin m, Q y * X (t + 1) (Fin.snoc s* y) ≤ X t s*`. -/
theorem theorem_B1_full_support_strengthening {m T : ℕ}
    (Δ : (k : ℕ) → (Fin k → Fin m) → Set (Fin m → ℝ))
    (hΔ_prob : ∀ k < T, ∀ s, ∀ q ∈ Δ k s, IsProbDist q)
    (P_atom : (k : ℕ) → (Fin k → Fin m) → Fin m → (Fin m → ℝ))
    (hP_mem : ∀ k < T, ∀ s y, P_atom k s y ∈ Δ k s)
    (hP_pos : ∀ k < T, ∀ s y, 0 < P_atom k s y y)
    (Q0 : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ))
    (hQ0_mem : ∀ k < T, ∀ s, Q0 k s ∈ Δ k s)
    (X : (k : ℕ) → (Fin k → Fin m) → ℝ)
    (hX_super : ∀ K : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ),
      (∀ k < T, ∀ s, K k s ∈ Δ k s) →
      ∀ k < T, ∀ s : Fin k → Fin m,
        0 < pathProb K k s →
        ∑ y : Fin m, K k s y * X (k + 1) (Fin.snoc s y) ≤ X k s) :
    ∀ t < T, ∀ (sStar : Fin t → Fin m), ∀ Q ∈ Δ t sStar,
      ∑ y : Fin m, Q y * X (t + 1) (Fin.snoc sStar y) ≤ X t sStar := by
  intro t ht sStar Q hQ
  let K := pastedKernel t sStar Q P_atom Q0
  have hK_mem : ∀ k < T, ∀ s, K k s ∈ Δ k s :=
    pastedKernel_consistent Δ t ht sStar Q hQ P_atom hP_mem Q0 hQ0_mem
  have hpos : 0 < pathProb K t sStar :=
    pastedKernel_pathProb_pos t ht sStar Q P_atom hP_pos Q0
  have hsup := hX_super K hK_mem t ht sStar hpos
  have _ := hΔ_prob
  dsimp only [K] at hsup
  rwa [pastedKernel_step_eq] at hsup

/-- Corollary of Theorem B1: the supremum `Ē*[X_{t+1} | s*]` over all `Q ∈ Δ t s*`
    is bounded above by `X t s*` for EVERY history `s*`. -/
theorem theorem_B1_sup_le {m T : ℕ}
    (Δ : (k : ℕ) → (Fin k → Fin m) → Set (Fin m → ℝ))
    (hΔ_prob : ∀ k < T, ∀ s, ∀ q ∈ Δ k s, IsProbDist q)
    (P_atom : (k : ℕ) → (Fin k → Fin m) → Fin m → (Fin m → ℝ))
    (hP_mem : ∀ k < T, ∀ s y, P_atom k s y ∈ Δ k s)
    (hP_pos : ∀ k < T, ∀ s y, 0 < P_atom k s y y)
    (Q0 : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ))
    (hQ0_mem : ∀ k < T, ∀ s, Q0 k s ∈ Δ k s)
    (X : (k : ℕ) → (Fin k → Fin m) → ℝ)
    (hX_super : ∀ K : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ),
      (∀ k < T, ∀ s, K k s ∈ Δ k s) →
      ∀ k < T, ∀ s : Fin k → Fin m,
        0 < pathProb K k s →
        ∑ y : Fin m, K k s y * X (k + 1) (Fin.snoc s y) ≤ X k s)
    (t : ℕ) (ht : t < T) (sStar : Fin t → Fin m) :
    sSup {v : ℝ | ∃ Q ∈ Δ t sStar, v = ∑ y : Fin m, Q y * X (t + 1) (Fin.snoc sStar y)}
      ≤ X t sStar := by
  apply csSup_le
  · refine ⟨∑ y : Fin m, Q0 t sStar y * X (t + 1) (Fin.snoc sStar y), Q0 t sStar,
      hQ0_mem t ht sStar, rfl⟩
  · rintro v ⟨Q, hQ, rfl⟩
    exact theorem_B1_full_support_strengthening Δ hΔ_prob P_atom hP_mem hP_pos Q0 hQ0_mem
      X hX_super t ht sStar Q hQ

end TheoremB1

/-! ## Section 4: Proposition B2 — Counterexample Without Full Support (Gap `2 > 1`) -/

section PropositionB2

/-- Process `X₂(y₁, y₂) = 2 · 1_{y₂ ≠ 1/2}` from Proposition B2. -/
noncomputable def X2_B2 (_y1 y2 : ℝ) : ℝ :=
  if y2 = (1 / 2 : ℝ) then 0 else 2

/-- Off the null singleton `y₁ = θ`, under `P_θ` we have `Y₂ = 1/2` a.s., so
    `E_{P_θ}[X₂ | y₁] = 0 ≤ 1 = X₁(y₁)`. -/
theorem prop_B2_cond_exp_off_theta (θ y1 : ℝ) (hne : y1 ≠ θ) :
    (if y1 = θ then (1 : ℝ) else 0) * ((1 / 2 : ℝ) * X2_B2 y1 0 + (1 / 2 : ℝ) * X2_B2 y1 1)
      + (if y1 = θ then (0 : ℝ) else 1) * X2_B2 y1 (1 / 2) ≤ 1 := by
  simp [hne, X2_B2]

/-- Any round-2 superhedge `c + α * (y₂ - 1/2) ≥ X₂(y₁, y₂)` for all `y₂ ∈ [0, 1]`
    must satisfy `c ≥ 2` (strict gap `2 > 1 = X₁(y₁)`). -/
theorem prop_B2_superhedge_ge_two (y1 c α : ℝ)
    (h : ∀ y2 : ℝ, 0 ≤ y2 → y2 ≤ 1 → X2_B2 y1 y2 ≤ c + α * (y2 - 1 / 2)) :
    2 ≤ c := by
  have h0 := h 0 (by norm_num) (by norm_num)
  have h1 := h 1 (by norm_num) (by norm_num)
  simp [X2_B2] at h0 h1
  linarith

/-- The bound `c = 2` is attained by the constant strategy `c = 2, α = 0`. -/
theorem prop_B2_superhedge_attained (y1 y2 : ℝ) :
    X2_B2 y1 y2 ≤ 2 + 0 * (y2 - 1 / 2) := by
  simp only [X2_B2, zero_mul, add_zero]
  split_ifs <;> norm_num

/-- Non-existence of pathwise domination (2) in Proposition B2:
    No GT supermartingale `(M₀, M₁, M₂)` with `M₀ = 1` satisfies `M₂ ≥ X₂` everywhere
    on `[0, 1]²`, because round-2 superhedging forces `M₁(y₁) ≥ 2` for all `y₁`,
    and round-1 consistency forces `M₀ ≥ 2 > 1`. -/
theorem prop_B2_no_pathwise_dominator
    (M0 : ℝ) (M1 : ℝ → ℝ) (M2 : ℝ → ℝ → ℝ) (α2 : ℝ → ℝ)
    (hM0 : M0 = 1)
    (hdom : ∀ y1 y2 : ℝ, 0 ≤ y1 → y1 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 → X2_B2 y1 y2 ≤ M2 y1 y2)
    (hstep2 : ∀ y1 y2 : ℝ, 0 ≤ y1 → y1 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 →
      M2 y1 y2 ≤ M1 y1 + α2 y1 * (y2 - 1 / 2))
    (hstep1 : ∃ y1 : ℝ, 0 ≤ y1 ∧ y1 ≤ 1 ∧ M1 y1 ≤ M0) :
    False := by
  obtain ⟨y1, hy1_lo, hy1_hi, hM1_le⟩ := hstep1
  have h2_le : 2 ≤ M1 y1 := prop_B2_superhedge_ge_two y1 (M1 y1) (α2 y1) (fun y2 h0 h1 =>
    le_trans (hdom y1 y2 hy1_lo hy1_hi h0 h1) (hstep2 y1 y2 hy1_lo hy1_hi h0 h1))
  linarith

/-- Note on notion (3) (`𝒫`-a.s. domination): `M₀ = 1, M₁ = 0, M₂ = 0` is a valid
    nonnegative supermartingale that dominates `X` everywhere on `{y₂ = 1/2}`. -/
theorem prop_B2_as_dominator (y1 : ℝ) :
    X2_B2 y1 (1 / 2) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 := by
  simp [X2_B2]

end PropositionB2

/-! ## Section 5: Proposition B3 — Strict Composite `𝒫` With Full Support (Gap `1 > 0`) -/

section PropositionB3

/-- Process `X₁(y) = 1_{y = 0}` from Proposition B3. -/
noncomputable def X1_B3 (y : ℝ) : ℝ :=
  if y = 0 then 1 else 0

/-- For any law assigning mass `0` to `{0}` (in particular, any atomless law on `[-1, 1]`),
    `E_P[X₁] = P({0}) = 0 = X₀`. -/
theorem prop_B3_atomless_exp_zero (p0 : ℝ) (hp0 : p0 = 0) :
    p0 * X1_B3 0 + (1 - p0) * 0 = 0 := by
  simp [hp0]

/-- Any superhedge `c + α * y ≥ 1_{y = 0}` on `[-1, 1]` must satisfy `c ≥ 1`
    (gap `1 > 0 = X₀`). -/
theorem prop_B3_superhedge_ge_one (c α : ℝ)
    (h : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → X1_B3 y ≤ c + α * y) :
    1 ≤ c := by
  have h0 := h 0 (by norm_num) (by norm_num)
  simpa [X1_B3] using h0

/-- Attainment of `Ē[X₁] = 1` by the constant strategy `c = 1, α = 0`. -/
theorem prop_B3_superhedge_attained (y : ℝ) :
    X1_B3 y ≤ 1 + 0 * y := by
  simp only [X1_B3, zero_mul, add_zero]
  split_ifs <;> norm_num

end PropositionB3

/-! ## Section 6: Proposition B4 — Coarsened `σ(X_{1..t})` Gap `2 > 1` With Dominator -/

section PropositionB4

/-- Process `X₂(y₁, y₂) = 2 · 1_{y₁ = -1}` from Proposition B4. -/
noncomputable def X2_B4 (y1 _y2 : ℝ) : ℝ :=
  if y1 = -1 then 2 else 0

/-- For any discrete probability distribution `(y, p)` supported on `[-1, 1]` with mean `0`,
    `E_P[X₂] = 2 · P(Y₁ = -1) ≤ 1 = X₁`. -/
theorem prop_B4_expected_le_one {n : ℕ} (y p : Fin n → ℝ)
    (hprob : IsProbDist p)
    (_hlo : ∀ i, -1 ≤ y i) (hhi : ∀ i, y i ≤ 1)
    (hmean : ∑ i, p i * y i = 0) :
    ∑ i, p i * X2_B4 (y i) 0 ≤ 1 := by
  have hpoint : ∀ i : Fin n, p i * X2_B4 (y i) 0 ≤ p i * (1 - y i) := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (hprob.1 i)
    simp only [X2_B4]
    split_ifs with h
    · rw [h]; norm_num
    · linarith [hhi i]
  calc
    ∑ i, p i * X2_B4 (y i) 0 ≤ ∑ i, p i * (1 - y i) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = ∑ i, (p i - p i * y i) := by congr 1; ext i; ring
    _ = (∑ i, p i) - ∑ i, p i * y i := Finset.sum_sub_distrib p (fun i => p i * y i)
    _ = 1 - 0 := by rw [hprob.2, hmean]
    _ = 1 := by ring

/-- Strict pointwise failure of (1) at `y₁ = -1`: any round-2 superhedge
    `c + α * y₂ ≥ X₂(-1, y₂) = 2` on `[-1, 1]` forces `c ≥ 2 > 1 = X₁(-1)`. -/
theorem prop_B4_superhedge_at_neg_one (c α : ℝ)
    (h : ∀ y2 : ℝ, -1 ≤ y2 → y2 ≤ 1 → X2_B4 (-1) y2 ≤ c + α * y2) :
    2 ≤ c := by
  have h0 := h 0 (by norm_num) (by norm_num)
  simpa [X2_B4] using h0

/-- Complete pathwise dominator in Proposition B4:
    `M₀ = 1`, `M₁(y₁) = 1 - y₁`, `M₂(y₁, y₂) = 1 - y₁` is a valid nonnegative
    game-theoretic supermartingale (using strategies `α₁ = -1`, `α₂ = 0`) that
    dominates `X` everywhere on `[-1, 1]²`. -/
theorem prop_B4_full_pathwise_dominator (y1 y2 : ℝ) (_hlo : -1 ≤ y1) (hhi : y1 ≤ 1) :
    let M0 : ℝ := 1
    let M1 : ℝ := 1 - y1
    let M2 : ℝ := 1 - y1
    M1 = M0 + (-1) * y1 ∧
    M2 = M1 + 0 * y2 ∧
    0 ≤ M1 ∧
    X2_B4 y1 y2 ≤ M2 := by
  dsimp
  refine ⟨by ring, by ring, by linarith, ?_⟩
  simp only [X2_B4]
  split_ifs with h
  · rw [h]; norm_num
  · linarith

end PropositionB4

/-! ## Section 7: Proposition A2 — Collapse of Unbounded Linear Gambles on `ℝ` -/

section PropositionA2

/-- Real version of `unbounded_linear_nonneg_forces_zero`. -/
theorem unbounded_linear_nonneg_forces_zero_real (M0 α : ℝ)
    (h : ∀ y : ℝ, 0 ≤ M0 + α * y) : α = 0 := by
  by_contra hα
  have hbad := h (-(M0 + 1) / α)
  have hcalc : M0 + α * (-(M0 + 1) / α) = -1 := by
    field_simp [hα]
    ring
  linarith

/-- **Proposition A2 (Multi-step collapse)**: On `Y = ℝ` with unbounded linear gambles
    `Z = {α y : α ∈ ℝ}`, every nonnegative game-theoretic capital process
    `M_{t+1}(s, y) = M_t(s) + α_t(s) * y` must choose `α_t(s) = 0` everywhere, hence
    `M_t(s) = M_0` for ALL `t : ℕ` and ALL histories `s : Fin t → ℝ`. -/
theorem prop_A2_supermartingale_constant
    (M : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (α : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (hnonneg : ∀ t s, 0 ≤ M t s)
    (hstep : ∀ t s y, M (t + 1) (Fin.snoc s y) = M t s + α t s * y) :
    ∀ (t : ℕ) (s : Fin t → ℝ), M t s = M 0 Fin.elim0
  | 0, s => by
    congr 1
    exact Subsingleton.elim s Fin.elim0
  | t + 1, s => by
    have hα : α t (Fin.init s) = 0 :=
      unbounded_linear_nonneg_forces_zero_real (M t (Fin.init s)) (α t (Fin.init s))
        (fun y => by rw [← hstep]; exact hnonneg (t + 1) (Fin.snoc (Fin.init s) y))
    have heq : M (t + 1) s = M t (Fin.init s) := by
      have hs := hstep t (Fin.init s) (s (Fin.last t))
      rw [Fin.snoc_init_self, hα, zero_mul, add_zero] at hs
      exact hs
    rw [heq]
    exact prop_A2_supermartingale_constant M α hnonneg hstep t (Fin.init s)

/-- Consequence of Proposition A2: for any nonempty event `E` (witnessed by some path `ω`),
    any nonnegative supermartingale under `Z = {α y}` on `ℝ` superhedging `1_E` at time `T`
    must have initial capital `M₀ ≥ 1`. -/
theorem prop_A2_event_superhedge_ge_one
    (T : ℕ) (ω : Fin T → ℝ)
    (M : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (α : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (hnonneg : ∀ t s, 0 ≤ M t s)
    (hstep : ∀ t s y, M (t + 1) (Fin.snoc s y) = M t s + α t s * y)
    (hhedge : 1 ≤ M T ω) :
    1 ≤ M 0 Fin.elim0 := by
  rw [← prop_A2_supermartingale_constant M α hnonneg hstep T ω]
  exact hhedge

end PropositionA2

/-! ## Section 8: Finite-Step Structural Lemmas for Remaining Open Questions -/

section OpenQuestionStructure

/-- Weak duality (finite-horizon, discrete): for any sequentially consistent probability
    kernel `K` and any supermartingale `M` satisfying `∑ y, K t s y * M (t+1) (snoc s y) ≤ M t s`,
    we have `E_K[M_t] ≤ M_0` for all `t : ℕ`. -/
theorem weak_duality_finite {m : ℕ}
    (K : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ))
    (hK_nonneg : ∀ k s y, 0 ≤ K k s y)
    (M : (k : ℕ) → (Fin k → Fin m) → ℝ)
    (hM_super : ∀ k s, ∑ y : Fin m, K k s y * M (k + 1) (Fin.snoc s y) ≤ M k s) :
    ∀ (t : ℕ), ∑ s : Fin t → Fin m, pathProb K t s * M t s ≤ M 0 Fin.elim0
  | 0 => by
    have hsum : ∑ s : Fin 0 → Fin m, pathProb K 0 s * M 0 s = M 0 Fin.elim0 := by
      simp only [pathProb, one_mul, Fintype.sum_unique]
      exact congrArg (M 0) (Subsingleton.elim default Fin.elim0)
    linarith
  | t + 1 => by
    let e : (Fin t → Fin m) × Fin m ≃ (Fin (t + 1) → Fin m) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun s => (Fin.init s, s (Fin.last t))
        left_inv := fun ⟨s, y⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun s => Fin.snoc_init_self s }
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, pathProb, Fin.init_snoc, Fin.snoc_last, Fintype.sum_prod_type]
    have h1 :
        ∑ s : Fin t → Fin m, ∑ y : Fin m, pathProb K t s * K t s y * M (t + 1) (Fin.snoc s y)
          ≤ ∑ s : Fin t → Fin m, pathProb K t s * M t s := by
      apply Finset.sum_le_sum
      intro s _
      have hfactor :
          ∑ y : Fin m, pathProb K t s * K t s y * M (t + 1) (Fin.snoc s y)
            = pathProb K t s * ∑ y : Fin m, K t s y * M (t + 1) (Fin.snoc s y) := by
        rw [Finset.mul_sum]
        congr 1; ext y; ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left (hM_super t s) (pathProb_nonneg K hK_nonneg t s)
    exact le_trans h1 (weak_duality_finite K hK_nonneg M hM_super t)

/-- Backward-induction optimality characterization (relevant to Problem B under pathwise
    domination (2)): If `V` is the backward-induction upper expectation of `X_T` under
    one-step operator `Ebar` (monotone in its argument), then ANY game-theoretic supermartingale
    `M` dominating `X_T` at the horizon satisfies `V t s ≤ M t s` for ALL `t ≤ T` and ALL `s`. -/
theorem domination_ge_envelope {m T : ℕ}
    (Ebar : (k : ℕ) → (Fin k → Fin m) → (Fin m → ℝ) → ℝ)
    (hmono : ∀ k s f g, (∀ y, f y ≤ g y) → Ebar k s f ≤ Ebar k s g)
    (V M : (k : ℕ) → (Fin k → Fin m) → ℝ)
    (hV_term : ∀ s : Fin T → Fin m, V T s ≤ M T s)
    (hV_rec : ∀ k < T, ∀ s : Fin k → Fin m,
      V k s = Ebar k s (fun y => V (k + 1) (Fin.snoc s y)))
    (hM_super : ∀ k < T, ∀ s : Fin k → Fin m,
      Ebar k s (fun y => M (k + 1) (Fin.snoc s y)) ≤ M k s) :
    ∀ d (_hd : d ≤ T) (s : Fin (T - d) → Fin m), V (T - d) s ≤ M (T - d) s
  | 0, _, s => by simpa using hV_term s
  | d + 1, hd, s => by
    have hk_lt : T - (d + 1) < T := by omega
    have hsucc : T - (d + 1) + 1 = T - d := by omega
    have ih := domination_ge_envelope Ebar hmono V M hV_term hV_rec hM_super d (by omega)
    rw [hV_rec (T - (d + 1)) hk_lt s]
    apply le_trans _ (hM_super (T - (d + 1)) hk_lt s)
    apply hmono
    intro y
    have h := ih (hsucc ▸ Fin.snoc s y)
    have heq : ∀ {a b : ℕ} (hab : a = b) (x : Fin a → Fin m),
        (V b (hab ▸ x) ≤ M b (hab ▸ x)) → V a x ≤ M a x := by
      rintro a _ rfl x hx
      exact hx
    exact heq hsucc (Fin.snoc s y) h

/-- Symmetric linear-tilt dominator (generalizes Proposition B4 to arbitrary spike
    height `c ≥ 0` at `y₁ = +1`): `M₁(y₁) = c * (1 + y₁)` is nonnegative on `[-1, 1]`
    and dominates `2c · 1_{y₁ = +1}` pathwise while costing `M₀ = c` (matching `E_P[X₂] ≤ c`). -/
theorem prop_b4_sym_dominator (c y1 : ℝ) (hc : 0 ≤ c) (hlo : -1 ≤ y1) (_hhi : y1 ≤ 1) :
    c * (1 + y1) = c + c * y1 ∧
    0 ≤ c * (1 + y1) ∧
    (if y1 = 1 then 2 * c else 0) ≤ c * (1 + y1) := by
  refine ⟨by ring, mul_nonneg hc (by linarith), ?_⟩
  split_ifs with h
  · rw [h]; ring_nf; linarith
  · exact mul_nonneg hc (by linarith)

end OpenQuestionStructure

end FrongilloFull
