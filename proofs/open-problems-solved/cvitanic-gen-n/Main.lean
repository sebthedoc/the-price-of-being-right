import Mathlib

/-!
# Draft.lean — General-N Formalization for m = 2, n = N + 1 (ALL N ≥ 2) Smooth Truth Serum

Generalizes the Lean-verified `m = 2, n = 3` (`cvitanic-ts`) and `m = 2, n = 4`
(`cvitanic-n4`) constructions to ALL `N ≥ 2` (i.e., ALL `n = N + 1 ≥ 3` players,
`m = 2` types) for Cvitanić, Prelec, Radas, and Šikić (2026, arXiv:2611.38434).

Contents:
1. Exchangeable peer law structure (`ExchangeableLaw N`) with full support on
   `{0, 1}^{N+1}` and conditional means `x`, `y`.
2. General-N master identity:
     `(1 - y) * q N = ∑ k ∈ Finset.range N, (N.choose k : ℝ) * (y - k / N) * q k`
   and the sharp lower bound for `y > (N - 1) / N`:
     `(N * y - (N - 1)) * q (N - 1) < (1 - y) * q N`.
3. Smooth threshold bonus function `phi N v = (max 0 (v - (N - 1) / N)) ^ 2`
   and its `C¹` regularity (`ContDiff ℝ 1 (phi N)`), nonnegativity, upper bound
   `phi N v ≤ 1 / N ^ 2`, and sharp ratio bound `phi N y < (y - (N - 1) / N) / (1 - y)`
   for `y ∈ ((N - 1) / N, 1)`.
4. Explicit general-N `C¹` mechanism `mech_g N` (average Brier score +
   `K_{1,N} = (z - x)^2`, `K_{1,N-1} = -phi N y * (z - x)^2`, `K_{0,0} = (z - y)^2`,
   sign convention subtracted from base payoff), exact regret identities for all
   4 report cases, and the full strict IC theorem `explicit_Nway_bonus_strict_ic`
   for ALL `N ≥ 2`.
5. General-N alternating forward difference operator `altDiff N f`, proof that
   `altDiff N P = 0` for every polynomial `P` of degree `< N` (so every
   `(N - 1)`-peer-decomposable symmetric penalty has vanishing `Δ^N`), and proof
   that `Δ^N K₁ = (1 + N * phi N y) * (z - x)^2 > 0` for all `z ≠ x` and
   `Δ^N K₁^{bonus} = N * phi N y * (z - x)^2 > 0` for all `y > (N - 1) / N, z ≠ x`.
-/

namespace CvitanicGenN

open Finset BigOperators

/-- An exchangeable full-support law on `{0, 1}^{N+1}` (player 1 + `N` peers),
parameterized by specific-configuration probabilities `r k` (given `T₁ = 1`) and
`q k` (given `T₁ = 0`) for a peer vector with `k` ones, and conditional means `x, y`. -/
structure ExchangeableLaw (N : ℕ) where
  hN : 2 ≤ N
  x : ℝ
  y : ℝ
  r : ℕ → ℝ
  q : ℕ → ℝ
  hx0 : 0 < x
  hx1 : x < 1
  hy0 : 0 < y
  hy1 : y < 1
  hxy : x ≠ y
  hr_pos : ∀ k ≤ N, 0 < r k
  hq_pos : ∀ k ≤ N, 0 < q k
  r_sum : ∑ k ∈ range (N + 1), (N.choose k : ℝ) * r k = 1
  q_sum : ∑ k ∈ range (N + 1), (N.choose k : ℝ) * q k = 1
  r_mean : ∑ k ∈ range (N + 1), (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) * r k = x
  q_mean : ∑ k ∈ range (N + 1), (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) * q k = y

/-- General-N master identity:
`(1 - y) * q N = ∑_{k=0}^{N-1} C(N, k) * (y - k / N) * q k`. -/
theorem master_identity_gen_N {N : ℕ} (L : ExchangeableLaw N) :
    (1 - L.y) * L.q N =
      ∑ k ∈ range N, (N.choose k : ℝ) * (L.y - (k : ℝ) / (N : ℝ)) * L.q k := by
  have hzero :
      ∑ k ∈ range (N + 1), (N.choose k : ℝ) * (L.y - (k : ℝ) / (N : ℝ)) * L.q k = 0 := by
    have hsplit :
        ∀ k, (N.choose k : ℝ) * (L.y - (k : ℝ) / (N : ℝ)) * L.q k =
          L.y * ((N.choose k : ℝ) * L.q k) -
          (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) * L.q k := by
      intro k; ring
    simp_rw [hsplit]
    rw [sum_sub_distrib, ← mul_sum, L.q_sum, mul_one, L.q_mean, sub_self]
  rw [sum_range_succ] at hzero
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := L.hN; omega)
  have hlast : (N.choose N : ℝ) * (L.y - (N : ℝ) / (N : ℝ)) * L.q N = -(1 - L.y) * L.q N := by
    rw [Nat.choose_self, Nat.cast_one, one_mul, div_self hNpos]
    ring
  rw [hlast] at hzero
  linarith

/-- Sharp lower bound from the master identity when `y > (N - 1) / N`. -/
theorem master_identity_lower_bound {N : ℕ} (L : ExchangeableLaw N)
    (hy : ((N - 1 : ℕ) : ℝ) / (N : ℝ) < L.y) :
    (N : ℝ) * (L.y - ((N - 1 : ℕ) : ℝ) / (N : ℝ)) * L.q (N - 1) < (1 - L.y) * L.q N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by have := L.hN; omega)
  have hmaster := master_identity_gen_N L
  rw [hmaster]
  have hN_eq : N = (N - 1) + 1 := by have := L.hN; omega
  have hsplit :
      ∑ k ∈ range N, (N.choose k : ℝ) * (L.y - (k : ℝ) / (N : ℝ)) * L.q k =
      (∑ k ∈ range (N - 1), (N.choose k : ℝ) * (L.y - (k : ℝ) / (N : ℝ)) * L.q k) +
      (N.choose (N - 1) : ℝ) * (L.y - ((N - 1 : ℕ) : ℝ) / (N : ℝ)) * L.q (N - 1) := by
    have hrange : range N = range ((N - 1) + 1) := by rw [← hN_eq]
    rw [hrange, sum_range_succ]
  rw [hsplit]
  have hchoose : (N.choose (N - 1) : ℝ) = (N : ℝ) := by
    have hsub : N - (N - 1) = 1 := by have := L.hN; omega
    have hsym := Nat.choose_symm (by have := L.hN; omega : N - 1 ≤ N)
    rw [hsub, Nat.choose_one_right] at hsym
    rw [← hsym]
  rw [hchoose]
  have hsum_pos :
      0 < ∑ k ∈ range (N - 1), (N.choose k : ℝ) * (L.y - (k : ℝ) / (N : ℝ)) * L.q k := by
    apply sum_pos
    · intro k hk
      have hk_lt : k < N - 1 := mem_range.mp hk
      have hk_le : k ≤ N := by have := L.hN; omega
      have hch_pos : (0 : ℝ) < (N.choose k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hk_le)
      have hdiff_pos : 0 < L.y - (k : ℝ) / (N : ℝ) := by
        have hkle : (k : ℝ) / (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hk_lt)) (le_of_lt hNpos)
        linarith
      exact mul_pos (mul_pos hch_pos hdiff_pos) (L.hq_pos k hk_le)
    · rw [nonempty_range_iff]
      have := L.hN; omega
  linarith

/-- Smooth threshold bonus function `φ_N(v) = max(0, v - (N - 1) / N)²`. -/
noncomputable def phi (N : ℕ) (v : ℝ) : ℝ :=
  (max 0 (v - ((N - 1 : ℕ) : ℝ) / (N : ℝ))) ^ 2

theorem phi_nonneg (N : ℕ) (v : ℝ) : 0 ≤ phi N v := sq_nonneg _

theorem phi_eq_zero_of_le (N : ℕ) {v : ℝ} (hv : v ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ)) :
    phi N v = 0 := by
  unfold phi
  rw [max_eq_left (by linarith)]
  ring

theorem phi_pos_of_gt (N : ℕ) {v : ℝ} (hv : ((N - 1 : ℕ) : ℝ) / (N : ℝ) < v) :
    0 < phi N v := by
  unfold phi
  have h : 0 < v - ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by linarith
  rw [max_eq_right (le_of_lt h)]
  exact sq_pos_of_pos h

theorem phi_le_inv_sq {N : ℕ} (hN : 2 ≤ N) {v : ℝ} (hv : v < 1) :
    phi N v ≤ 1 / ((N : ℝ) ^ 2) := by
  unfold phi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  by_cases h : v - ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 0
  · rw [max_eq_left h]
    norm_num
  · push Not at h
    rw [max_eq_right (le_of_lt h)]
    have hupper : v - ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [hcast]
      have h1 : 1 - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by
        field_simp [ne_of_gt hNpos]; ring
      linarith
    have hsq : (v - ((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt h) hupper 2
    simpa [div_pow, one_pow] using hsq

/-- Key sharp bound: for `y ∈ ((N - 1)/N, 1)`, `φ_N(y) < (y - (N - 1)/N) / (1 - y)`. -/
theorem phi_lt_exact_ratio {N : ℕ} (hN : 2 ≤ N) {y : ℝ}
    (hy1 : ((N - 1 : ℕ) : ℝ) / (N : ℝ) < y) (hy2 : y < 1) :
    phi N y < (y - ((N - 1 : ℕ) : ℝ) / (N : ℝ)) / (1 - y) := by
  unfold phi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  set t := y - ((N - 1 : ℕ) : ℝ) / (N : ℝ) with ht_def
  have ht_pos : 0 < t := by linarith
  have h1my_pos : 0 < 1 - y := by linarith
  rw [max_eq_right (le_of_lt ht_pos)]
  have hsum : t + (1 - y) = 1 / (N : ℝ) := by
    rw [ht_def, hcast]
    field_simp [ne_of_gt hNpos]; ring
  have ht_lt : t < 1 := by
    have : 1 / (N : ℝ) < 1 := by
      rw [div_lt_one hNpos]
      exact_mod_cast (by omega : 1 < N)
    linarith
  have h1my_lt : 1 - y < 1 := by
    have : 1 / (N : ℝ) < 1 := by
      rw [div_lt_one hNpos]
      exact_mod_cast (by omega : 1 < N)
    linarith
  rw [lt_div_iff₀ h1my_pos]
  nlinarith

/-- Brier proper scoring rule `S(z, k) = 2zk - z²`. -/
def brier (z k : ℝ) : ℝ := 2 * z * k - z ^ 2

/-- Average Brier score over `N` peers when `k` peers report `1`. -/
noncomputable def avgBrier (N k : ℕ) (z : ℝ) : ℝ :=
  ((k : ℝ) * brier z 1 + ((N : ℝ) - (k : ℝ)) * brier z 0) / (N : ℝ)

/-- Effective payoffs `g_{j,k}(z, x, y)` of the explicit general-N `C¹` mechanism.
Sign convention: penalties `K` are subtracted from `avgBrier`, so
- `K_{1, N} = (z - x)²` (payoff term `-(z - x)²`)
- `K_{1, N-1} = -phi N y * (z - x)²` (payoff bonus term `+phi N y * (z - x)²`)
- `K_{0, 0} = (z - y)²` (payoff term `-(z - y)²`)
- all other `K_{j, k} = 0`. -/
noncomputable def penalty (N : ℕ) (j : Bool) (k : ℕ) (z x y : ℝ) : ℝ :=
  if j then
    if k = N then (z - x) ^ 2
    else if k = N - 1 then -phi N y * (z - x) ^ 2
    else 0
  else
    if k = 0 then (z - y) ^ 2
    else 0

noncomputable def mech_g (N : ℕ) (j : Bool) (k : ℕ) (z x y : ℝ) : ℝ :=
  avgBrier N k z - penalty N j k z x y

/-- Expected payoff under peer weights `w` (either `L.r` or `L.q`). -/
noncomputable def expectedPayoff (N : ℕ) (w : ℕ → ℝ) (j : Bool) (z x y : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1), (N.choose k : ℝ) * w k * mech_g N j k z x y

/-- The average Brier score has exact Bregman divergence `(p - z)²`. -/
theorem avgBrier_regret (N : ℕ) (hN : 2 ≤ N) (w : ℕ → ℝ) (p z : ℝ)
    (hsum : ∑ k ∈ range (N + 1), (N.choose k : ℝ) * w k = 1)
    (hmean : ∑ k ∈ range (N + 1), (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) * w k = p) :
    (∑ k ∈ range (N + 1), (N.choose k : ℝ) * w k * avgBrier N k p) -
    (∑ k ∈ range (N + 1), (N.choose k : ℝ) * w k * avgBrier N k z) =
    (p - z) ^ 2 := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← sum_sub_distrib]
  have hterm : ∀ k : ℕ,
      (N.choose k : ℝ) * w k * avgBrier N k p -
      (N.choose k : ℝ) * w k * avgBrier N k z =
      (2 * (p - z)) * ((N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) * w k) +
      (z ^ 2 - p ^ 2) * ((N.choose k : ℝ) * w k) := by
    intro k
    unfold avgBrier brier
    field_simp [hNpos]
    ring
  simp_rw [hterm]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hmean, hsum]
  ring

/-- Helper: expected penalty for `j = true`. -/
theorem expected_penalty_true {N : ℕ} (hN : 2 ≤ N) (w : ℕ → ℝ) (z x y : ℝ) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * w k * penalty N true k z x y =
      w N * (z - x) ^ 2 - (N : ℝ) * w (N - 1) * phi N y * (z - x) ^ 2 := by
  have hN_eq : N = (N - 1) + 1 := by omega
  have hne : N - 1 ≠ N := by omega
  have hchoose : (N.choose (N - 1) : ℝ) = (N : ℝ) := by
    have hsub : N - (N - 1) = 1 := by omega
    have hsym := Nat.choose_symm (by omega : N - 1 ≤ N)
    rw [hsub, Nat.choose_one_right] at hsym
    rw [← hsym]
  rw [sum_range_succ]
  have hlast : (N.choose N : ℝ) * w N * penalty N true N z x y = w N * (z - x) ^ 2 := by
    unfold penalty; simp [Nat.choose_self]
  rw [hlast]
  conv_lhs => arg 1; arg 1; rw [hN_eq]
  rw [sum_range_succ]
  have hpenult : (N.choose (N - 1) : ℝ) * w (N - 1) * penalty N true (N - 1) z x y =
      -(N : ℝ) * w (N - 1) * phi N y * (z - x) ^ 2 := by
    unfold penalty
    simp [hne, hchoose]
    ring
  rw [hpenult]
  have hrest :
      ∑ k ∈ range (N - 1), (N.choose k : ℝ) * w k * penalty N true k z x y = 0 := by
    apply sum_eq_zero
    intro k hk
    have hk_lt : k < N - 1 := mem_range.mp hk
    have h1 : k ≠ N := by omega
    have h2 : k ≠ N - 1 := by omega
    unfold penalty
    simp [h1, h2]
  rw [hrest]
  ring

/-- Helper: expected penalty for `j = false`. -/
theorem expected_penalty_false {N : ℕ} (w : ℕ → ℝ) (z x y : ℝ) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * w k * penalty N false k z x y =
      w 0 * (z - y) ^ 2 := by
  rw [sum_range_succ']
  have h0 : (N.choose 0 : ℝ) * w 0 * penalty N false 0 z x y = w 0 * (z - y) ^ 2 := by
    unfold penalty; simp
  rw [h0]
  have hrest :
      ∑ k ∈ range N, (N.choose (k + 1) : ℝ) * w (k + 1) * penalty N false (k + 1) z x y = 0 := by
    apply sum_eq_zero
    intro k _
    unfold penalty
    simp
  rw [hrest, zero_add]

/-- Honest penalty vanishes for both types. -/
theorem honest_penalty_true {N : ℕ} (hN : 2 ≤ N) (w : ℕ → ℝ) (x y : ℝ) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * w k * penalty N true k x x y = 0 := by
  rw [expected_penalty_true hN]; ring

theorem honest_penalty_false {N : ℕ} (w : ℕ → ℝ) (x y : ℝ) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * w k * penalty N false k y x y = 0 := by
  rw [expected_penalty_false]; ring

/-- Decomposition of expected payoff into average Brier minus expected penalty. -/
theorem expectedPayoff_eq (N : ℕ) (w : ℕ → ℝ) (j : Bool) (z x y : ℝ) :
    expectedPayoff N w j z x y =
      (∑ k ∈ range (N + 1), (N.choose k : ℝ) * w k * avgBrier N k z) -
      (∑ k ∈ range (N + 1), (N.choose k : ℝ) * w k * penalty N j k z x y) := by
  unfold expectedPayoff mech_g
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _; ring

/-- Exact regret identities for all 4 report cases (ALL `N ≥ 2`). -/
theorem regret_U1_same {N : ℕ} (L : ExchangeableLaw N) (z : ℝ) :
    expectedPayoff N L.r true L.x L.x L.y - expectedPayoff N L.r true z L.x L.y =
      (L.x - z) ^ 2 * (1 + L.r N - (N : ℝ) * L.r (N - 1) * phi N L.y) := by
  rw [expectedPayoff_eq, expectedPayoff_eq, honest_penalty_true L.hN, expected_penalty_true L.hN]
  have hb := avgBrier_regret N L.hN L.r L.x z L.r_sum L.r_mean
  linarith [hb, show (z - L.x) ^ 2 = (L.x - z) ^ 2 by ring]

theorem regret_U1_wrong {N : ℕ} (L : ExchangeableLaw N) (z : ℝ) :
    expectedPayoff N L.r true L.x L.x L.y - expectedPayoff N L.r false z L.x L.y =
      (L.x - z) ^ 2 + L.r 0 * (z - L.y) ^ 2 := by
  rw [expectedPayoff_eq, expectedPayoff_eq, honest_penalty_true L.hN, expected_penalty_false]
  have hb := avgBrier_regret N L.hN L.r L.x z L.r_sum L.r_mean
  linarith

theorem regret_U0_same {N : ℕ} (L : ExchangeableLaw N) (z : ℝ) :
    expectedPayoff N L.q false L.y L.x L.y - expectedPayoff N L.q false z L.x L.y =
      (L.y - z) ^ 2 * (1 + L.q 0) := by
  rw [expectedPayoff_eq, expectedPayoff_eq, honest_penalty_false, expected_penalty_false]
  have hb := avgBrier_regret N L.hN L.q L.y z L.q_sum L.q_mean
  linarith [hb, show (z - L.y) ^ 2 = (L.y - z) ^ 2 by ring]

theorem regret_U0_wrong {N : ℕ} (L : ExchangeableLaw N) (z : ℝ) :
    expectedPayoff N L.q false L.y L.x L.y - expectedPayoff N L.q true z L.x L.y =
      (L.y - z) ^ 2 + (z - L.x) ^ 2 * (L.q N - (N : ℝ) * L.q (N - 1) * phi N L.y) := by
  rw [expectedPayoff_eq, expectedPayoff_eq, honest_penalty_false, expected_penalty_true L.hN]
  have hb := avgBrier_regret N L.hN L.q L.y z L.q_sum L.q_mean
  linarith

/-- Full strict IC theorem for ALL `N ≥ 2` (ALL `n = N + 1 ≥ 3`, `m = 2`). -/
theorem explicit_Nway_bonus_strict_ic {N : ℕ} (L : ExchangeableLaw N) (z : ℝ) :
    (z ≠ L.x → expectedPayoff N L.r true L.x L.x L.y > expectedPayoff N L.r true z L.x L.y) ∧
    (expectedPayoff N L.r true L.x L.x L.y > expectedPayoff N L.r false z L.x L.y) ∧
    (z ≠ L.y → expectedPayoff N L.q false L.y L.x L.y > expectedPayoff N L.q false z L.x L.y) ∧
    (expectedPayoff N L.q false L.y L.x L.y > expectedPayoff N L.q true z L.x L.y) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by have := L.hN; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Type 1 same-answer deviation (1, z), z ≠ x
    intro hzx
    have hreg := regret_U1_same L z
    have hphi : phi N L.y ≤ 1 / ((N : ℝ) ^ 2) := phi_le_inv_sq L.hN L.hy1
    have hN_le_one : (N : ℝ) * L.r (N - 1) ≤ 1 := by
      have hmem : N - 1 ∈ range (N + 1) := mem_range.mpr (by have := L.hN; omega)
      have hsingle :
          (N.choose (N - 1) : ℝ) * L.r (N - 1) ≤
            ∑ k ∈ range (N + 1), (N.choose k : ℝ) * L.r k := by
        apply single_le_sum (f := fun k => (N.choose k : ℝ) * L.r k)
        · intro k hk
          have hk_le : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
          exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (L.hr_pos k hk_le))
        · exact hmem
      have hchoose : (N.choose (N - 1) : ℝ) = (N : ℝ) := by
        have hsub : N - (N - 1) = 1 := by have := L.hN; omega
        have hsym := Nat.choose_symm (by have := L.hN; omega : N - 1 ≤ N)
        rw [hsub, Nat.choose_one_right] at hsym
        rw [← hsym]
      rw [hchoose, L.r_sum] at hsingle
      exact hsingle
    have hrN : 0 < L.r N := L.hr_pos N le_rfl
    have hNr_nn : 0 ≤ (N : ℝ) * L.r (N - 1) :=
      mul_nonneg (le_of_lt hNpos) (le_of_lt (L.hr_pos (N - 1) (by omega)))
    have hinv_le : 1 / ((N : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hNpos)]
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by have := L.hN; omega : 1 ≤ N)
      nlinarith
    have hbound : (N : ℝ) * L.r (N - 1) * phi N L.y ≤ 1 := by
      calc (N : ℝ) * L.r (N - 1) * phi N L.y
          ≤ (N : ℝ) * L.r (N - 1) * (1 / ((N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hphi hNr_nn
        _ ≤ 1 * (1 / ((N : ℝ) ^ 2)) := by
            apply mul_le_mul_of_nonneg_right hN_le_one
            positivity
        _ = 1 / ((N : ℝ) ^ 2) := one_mul _
        _ ≤ 1 := hinv_le
    have hcoef : 0 < 1 + L.r N - (N : ℝ) * L.r (N - 1) * phi N L.y := by linarith
    have hsq : 0 < (L.x - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hzx))
    linarith [mul_pos hsq hcoef]
  · -- Type 1 wrong-answer deviation (0, z)
    have hreg := regret_U1_wrong L z
    have hr0 : 0 < L.r 0 := L.hr_pos 0 (Nat.zero_le N)
    by_cases hzx : z = L.x
    · subst hzx
      have hsq : 0 < (L.x - L.y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr L.hxy)
      linarith [mul_pos hr0 hsq]
    · have hsq : 0 < (L.x - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hzx))
      have hnn : 0 ≤ L.r 0 * (z - L.y) ^ 2 := mul_nonneg (le_of_lt hr0) (sq_nonneg _)
      linarith
  · -- Type 0 same-answer deviation (0, z), z ≠ y
    intro hzy
    have hreg := regret_U0_same L z
    have hq0 : 0 < L.q 0 := L.hq_pos 0 (Nat.zero_le N)
    have hsq : 0 < (L.y - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hzy))
    have hcoef : 0 < 1 + L.q 0 := by linarith
    linarith [mul_pos hsq hcoef]
  · -- Type 0 wrong-answer deviation (1, z)
    have hreg := regret_U0_wrong L z
    have hqN : 0 < L.q N := L.hq_pos N le_rfl
    have hpen : 0 < L.q N - (N : ℝ) * L.q (N - 1) * phi N L.y := by
      by_cases hy : L.y ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ)
      · rw [phi_eq_zero_of_le N hy]; linarith
      · push Not at hy
        have hlb := master_identity_lower_bound L hy
        have hratio := phi_lt_exact_ratio L.hN hy L.hy1
        have hNq_pos : 0 < (N : ℝ) * L.q (N - 1) :=
          mul_pos hNpos (L.hq_pos (N - 1) (by omega))
        have h1my_pos : 0 < 1 - L.y := by linarith [L.hy1]
        have hstep1 :
            (N : ℝ) * L.q (N - 1) * phi N L.y <
            (N : ℝ) * L.q (N - 1) * ((L.y - ((N - 1 : ℕ) : ℝ) / (N : ℝ)) / (1 - L.y)) :=
          mul_lt_mul_of_pos_left hratio hNq_pos
        have hstep2 :
            (N : ℝ) * L.q (N - 1) * ((L.y - ((N - 1 : ℕ) : ℝ) / (N : ℝ)) / (1 - L.y)) <
            L.q N := by
          have heq :
              (N : ℝ) * L.q (N - 1) * ((L.y - ((N - 1 : ℕ) : ℝ) / (N : ℝ)) / (1 - L.y)) =
              ((N : ℝ) * (L.y - ((N - 1 : ℕ) : ℝ) / (N : ℝ)) * L.q (N - 1)) / (1 - L.y) := by
            ring
          rw [heq, div_lt_iff₀ h1my_pos]
          linarith
        linarith
    by_cases hzy : z = L.y
    · subst hzy
      have hsq : 0 < (L.y - L.x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm L.hxy))
      linarith [mul_pos hsq hpen]
    · have hsq : 0 < (L.y - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hzy))
      have hnn : 0 ≤ (z - L.x) ^ 2 * (L.q N - (N : ℝ) * L.q (N - 1) * phi N L.y) :=
        mul_nonneg (sq_nonneg _) (le_of_lt hpen)
      linarith

/-- Forward difference operator `fwdDiff f k = f (k + 1) - f k` and its `d`-th iterate. -/
def fwdDiff (f : ℕ → ℝ) (k : ℕ) : ℝ := f (k + 1) - f k

def fwdDiffIter : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, k => f k
  | d + 1, f, k => fwdDiffIter d (fwdDiff f) k

/-- Alternating N-th difference `Δ^N f = ∑_{k=0}^N (-1)^{N-k} C(N, k) f(k)`. -/
def altDiff (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (N + 1), ((-1 : ℝ) ^ (N - k)) * (N.choose k : ℝ) * f k

/-- Any polynomial of degree `< N` has vanishing `N`-th iterated forward difference. -/
theorem fwdDiffIter_poly_eq_zero :
    ∀ (d : ℕ) (P : Polynomial ℝ), P.natDegree < d →
      ∀ k : ℕ, fwdDiffIter d (fun n : ℕ => P.eval (n : ℝ)) k = 0 := by
  intro d
  induction d with
  | zero =>
    intro P hP
    omega
  | succ d ih =>
    intro P hP k
    cases d with
    | zero =>
      have hconst : P = Polynomial.C (P.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      change fwdDiff (fun n : ℕ => P.eval (n : ℝ)) k = 0
      unfold fwdDiff
      rw [hconst]
      simp
    | succ d' =>
      change fwdDiffIter (d' + 1) (fwdDiff (fun n : ℕ => P.eval (n : ℝ))) k = 0
      let Q : Polynomial ℝ := P.comp (Polynomial.X + 1) - P
      have hfun : fwdDiff (fun n : ℕ => P.eval (n : ℝ)) = fun n : ℕ => Q.eval (n : ℝ) := by
        funext n
        unfold fwdDiff
        simp [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
      rw [hfun]
      have hdegQ : Q.natDegree < d' + 1 := by
        by_cases hP0 : P = 0
        · simp [Q, hP0]
        · by_cases hle : P.natDegree = 0
          · have hconst : P = Polynomial.C (P.coeff 0) :=
              Polynomial.eq_C_of_natDegree_eq_zero hle
            have hQ0 : Q = 0 := by
              change P.comp (Polynomial.X + 1) - P = 0
              rw [hconst, Polynomial.C_comp, sub_self]
            simp [hQ0]
          · apply Nat.lt_of_le_of_lt _ (by omega : P.natDegree - 1 < d' + 1)
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro m hm
            have hge : P.natDegree ≤ m := by omega
            have hcoeff_sub : Q.coeff m = (P.comp (Polynomial.X + 1)).coeff m - P.coeff m :=
              Polynomial.coeff_sub _ _ m
            rw [hcoeff_sub]
            have hq_deg : (Polynomial.X + (1 : Polynomial ℝ)).natDegree = 1 :=
              Polynomial.natDegree_X_add_C 1
            have hq_lc : (Polynomial.X + (1 : Polynomial ℝ)).leadingCoeff = 1 :=
              Polynomial.leadingCoeff_X_add_C 1
            have hcomp_deg : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
              rw [Polynomial.natDegree_comp, hq_deg, mul_one]
            by_cases hgt : P.natDegree < m
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P.comp (Polynomial.X + 1)).natDegree < m), sub_self]
            · have hm_eq : m = P.natDegree := by omega
              rw [hm_eq]
              have hlc_eq : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
                rw [Polynomial.leadingCoeff_comp (by rw [hq_deg]; decide), hq_lc, one_pow, mul_one]
              have hcoeff_eq :
                  (P.comp (Polynomial.X + 1)).coeff P.natDegree = P.coeff P.natDegree := by
                calc (P.comp (Polynomial.X + 1)).coeff P.natDegree
                    = (P.comp (Polynomial.X + 1)).coeff (P.comp (Polynomial.X + 1)).natDegree := by
                      rw [hcomp_deg]
                  _ = (P.comp (Polynomial.X + 1)).leadingCoeff := Polynomial.coeff_natDegree
                  _ = P.leadingCoeff := hlc_eq
                  _ = P.coeff P.natDegree := Polynomial.coeff_natDegree
              rw [hcoeff_eq, sub_self]
      exact ih Q hdegQ k

/-- `altDiff` equals `fwdDiffIter` at `0` for every `N`. -/
theorem altDiff_eq_fwdDiffIter :
    ∀ (N : ℕ) (f : ℕ → ℝ) (k : ℕ),
      fwdDiffIter N f k =
        ∑ j ∈ range (N + 1), ((-1 : ℝ) ^ (N - j)) * (N.choose j : ℝ) * f (k + j) := by
  intro N
  induction N with
  | zero =>
    intro f k
    simp [fwdDiffIter]
  | succ N ih =>
    intro f k
    change fwdDiffIter N (fwdDiff f) k = _
    rw [ih (fwdDiff f) k]
    unfold fwdDiff
    have hsplit :
        ∀ j, ((-1 : ℝ) ^ (N - j)) * (N.choose j : ℝ) * (f (k + j + 1) - f (k + j)) =
          ((-1 : ℝ) ^ (N - j)) * (N.choose j : ℝ) * f (k + (j + 1)) -
          ((-1 : ℝ) ^ (N - j)) * (N.choose j : ℝ) * f (k + j) := by
      intro j; ring_nf
    simp_rw [hsplit]
    rw [sum_sub_distrib]
    conv_rhs => rw [sum_range_succ']
    have hr0 :
        ((-1 : ℝ) ^ (N + 1 - 0)) * ((N + 1).choose 0 : ℝ) * f (k + 0) =
        -((-1 : ℝ) ^ N * f k) := by
      simp [pow_succ]
    rw [hr0]
    conv_rhs => arg 1; rw [sum_range_succ]
    have hrN :
        ((-1 : ℝ) ^ (N + 1 - (N + 1))) * ((N + 1).choose (N + 1) : ℝ) * f (k + (N + 1)) =
        f (k + (N + 1)) := by
      simp
    rw [hrN]
    conv_lhs => arg 1; rw [sum_range_succ]
    conv_lhs => arg 2; rw [sum_range_succ']
    have hl_top :
        ((-1 : ℝ) ^ (N - N)) * (N.choose N : ℝ) * f (k + (N + 1)) = f (k + (N + 1)) := by
      simp
    have hl_bot :
        ((-1 : ℝ) ^ (N - 0)) * (N.choose 0 : ℝ) * f (k + 0) = (-1 : ℝ) ^ N * f k := by
      simp
    rw [hl_top, hl_bot]
    have hmid :
        (∑ j ∈ range N, ((-1 : ℝ) ^ (N - j)) * (N.choose j : ℝ) * f (k + (j + 1))) -
        (∑ j ∈ range N, ((-1 : ℝ) ^ (N - (j + 1))) * (N.choose (j + 1) : ℝ) * f (k + (j + 1))) =
        ∑ j ∈ range N,
          ((-1 : ℝ) ^ (N + 1 - (j + 1))) * ((N + 1).choose (j + 1) : ℝ) * f (k + (j + 1)) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      have hj_lt : j < N := mem_range.mp hj
      have hsub1 : N + 1 - (j + 1) = N - j := by omega
      have hsub2 : N - j = (N - (j + 1)) + 1 := by omega
      have hpow : (-1 : ℝ) ^ (N - (j + 1)) = -((-1 : ℝ) ^ (N - j)) := by
        rw [hsub2, pow_succ]; ring
      have hpascal : ((N + 1).choose (j + 1) : ℝ) =
          (N.choose j : ℝ) + (N.choose (j + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ N j
      rw [hsub1, hpow, hpascal]
      ring
    linarith [hmid]

/-- Non-`(N-1)`-peer-decomposability criterion: every symmetric `(N - 1)`-peer-decomposable
penalty is a polynomial of degree `< N` in `k`, so its `altDiff N` vanishes identically. -/
theorem altDiff_poly_lt_eq_zero (N : ℕ) (P : Polynomial ℝ) (hP : P.natDegree < N) :
    altDiff N (fun k : ℕ => P.eval (k : ℝ)) = 0 := by
  have h := altDiff_eq_fwdDiffIter N (fun k : ℕ => P.eval (k : ℝ)) 0
  simp only [zero_add] at h
  unfold altDiff
  rw [← h]
  exact fwdDiffIter_poly_eq_zero N P hP 0

/-- Exact `altDiff N` of our mechanism's type-1 penalty:
`Δ^N K₁ = (1 + N * φ_N(y)) * (z - x)²`. -/
theorem altDiff_penalty_true_eq {N : ℕ} (hN : 2 ≤ N) (z x y : ℝ) :
    altDiff N (fun k => penalty N true k z x y) =
      (1 + (N : ℝ) * phi N y) * (z - x) ^ 2 := by
  unfold altDiff
  have hN_eq : N = (N - 1) + 1 := by omega
  have hne : N - 1 ≠ N := by omega
  have hchoose : (N.choose (N - 1) : ℝ) = (N : ℝ) := by
    have hsub : N - (N - 1) = 1 := by omega
    have hsym := Nat.choose_symm (by omega : N - 1 ≤ N)
    rw [hsub, Nat.choose_one_right] at hsym
    rw [← hsym]
  rw [sum_range_succ]
  have hlast :
      ((-1 : ℝ) ^ (N - N)) * (N.choose N : ℝ) * penalty N true N z x y = (z - x) ^ 2 := by
    unfold penalty; simp
  rw [hlast]
  conv_lhs => arg 1; arg 1; rw [hN_eq]
  rw [sum_range_succ]
  have hpenult :
      ((-1 : ℝ) ^ (N - (N - 1))) * (N.choose (N - 1) : ℝ) * penalty N true (N - 1) z x y =
      (N : ℝ) * phi N y * (z - x) ^ 2 := by
    have hsub : N - (N - 1) = 1 := by omega
    unfold penalty
    simp [hsub, hne, hchoose]
    ring
  rw [hpenult]
  have hrest :
      ∑ k ∈ range (N - 1),
        ((-1 : ℝ) ^ (N - k)) * (N.choose k : ℝ) * penalty N true k z x y = 0 := by
    apply sum_eq_zero
    intro k hk
    have hk_lt : k < N - 1 := mem_range.mp hk
    have h1 : k ≠ N := by omega
    have h2 : k ≠ N - 1 := by omega
    unfold penalty
    simp [h1, h2]
  rw [hrest]
  ring

/-- Genuinely N-way (non-`(N-1)`-peer-decomposable): `Δ^N K₁ > 0` for all `N ≥ 2, z ≠ x`. -/
theorem non_decomposable_Nway {N : ℕ} (hN : 2 ≤ N) (z x y : ℝ) (hzx : z ≠ x) :
    altDiff N (fun k => penalty N true k z x y) > 0 := by
  rw [altDiff_penalty_true_eq hN]
  have hsq : 0 < (z - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hzx)
  have hphi : 0 ≤ phi N y := phi_nonneg N y
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (by nlinarith) hsq

/-- Even the bonus component alone is strictly N-way for all `N ≥ 2, y > (N-1)/N, z ≠ x`. -/
theorem bonus_only_non_decomposable_Nway {N : ℕ} (hN : 2 ≤ N) (z x y : ℝ)
    (hy : ((N - 1 : ℕ) : ℝ) / (N : ℝ) < y) (hzx : z ≠ x) :
    altDiff N (fun k => if k = N - 1 then -phi N y * (z - x) ^ 2 else 0) > 0 := by
  unfold altDiff
  have hN_eq : N = (N - 1) + 1 := by omega
  have hne : N - 1 ≠ N := by omega
  have hchoose : (N.choose (N - 1) : ℝ) = (N : ℝ) := by
    have hsub : N - (N - 1) = 1 := by omega
    have hsym := Nat.choose_symm (by omega : N - 1 ≤ N)
    rw [hsub, Nat.choose_one_right] at hsym
    rw [← hsym]
  rw [sum_range_succ]
  have hlast :
      ((-1 : ℝ) ^ (N - N)) * (N.choose N : ℝ) *
        (if N = N - 1 then -phi N y * (z - x) ^ 2 else 0) = 0 := by
    simp [Ne.symm hne]
  rw [hlast, add_zero]
  conv_lhs => arg 1; rw [hN_eq]
  rw [sum_range_succ]
  have hpenult :
      ((-1 : ℝ) ^ (N - (N - 1))) * (N.choose (N - 1) : ℝ) *
        (if N - 1 = N - 1 then -phi N y * (z - x) ^ 2 else 0) =
      (N : ℝ) * phi N y * (z - x) ^ 2 := by
    have hsub : N - (N - 1) = 1 := by omega
    simp [hsub, hchoose]
    ring
  rw [hpenult]
  have hrest :
      ∑ k ∈ range (N - 1),
        ((-1 : ℝ) ^ (N - k)) * (N.choose k : ℝ) *
          (if k = N - 1 then -phi N y * (z - x) ^ 2 else 0) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hk_lt : k < N - 1 := mem_range.mp hk
    have h2 : k ≠ N - 1 := by omega
    simp [h2]
  rw [hrest, zero_add]
  have hsq : 0 < (z - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hzx)
  have hphi : 0 < phi N y := phi_pos_of_gt N hy
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (mul_pos hNpos hphi) hsq

/-- `C¹` smoothness of `φ_N(v) = max(0, v - (N-1)/N)²` on all of `ℝ`. -/
theorem phi_contDiff_one (N : ℕ) : ContDiff ℝ 1 (phi N) := by
  have hbase : ContDiff ℝ 1 (fun t : ℝ => (max 0 t) ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨?_, ?_⟩
    · intro t
      have hderiv : HasDerivAt (fun s : ℝ => (max 0 s) ^ 2) (2 * max 0 t) t := by
        by_cases ht : 0 < t
        · have heq : (fun s : ℝ => (max 0 s) ^ 2) =ᶠ[nhds t] (fun s : ℝ => s ^ 2) := by
            filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds ht] with s hs
            rw [max_eq_right (le_of_lt (show (0 : ℝ) < s from hs))]
          rw [max_eq_right (le_of_lt ht)]
          have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          exact hd.congr_of_eventuallyEq heq
        · by_cases ht0 : t < 0
          · have heq : (fun s : ℝ => (max 0 s) ^ 2) =ᶠ[nhds t] (fun _ : ℝ => (0 : ℝ)) := by
              filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds ht0] with s hs
              rw [max_eq_left (le_of_lt (show s < (0 : ℝ) from hs))]; ring
            rw [max_eq_left (le_of_lt ht0), mul_zero]
            exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
          · have hteq : t = 0 := le_antisymm (not_lt.mp ht) (not_lt.mp ht0)
            subst hteq
            rw [max_self, mul_zero]
            rw [hasDerivAt_iff_isLittleO_nhds_zero]
            have hbound : ∀ h : ℝ, ‖(max 0 h) ^ 2 - (0 : ℝ) - 0‖ ≤ ‖h‖ * ‖h‖ := by
              intro h
              simp only [sub_zero, Real.norm_eq_abs, abs_sq]
              by_cases hh : 0 ≤ h
              · rw [max_eq_right hh, sq, abs_of_nonneg hh]
              · rw [max_eq_left (le_of_lt (not_le.mp hh))]; simp [mul_self_nonneg]
            refine Asymptotics.IsLittleO.of_bound ?_
            intro c hc
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
            rw [Metric.mem_ball, dist_zero_right] at hh
            calc ‖(max 0 (0 + h)) ^ 2 - (max 0 (0 : ℝ)) ^ 2 - h • (0 : ℝ)‖
                = ‖(max 0 h) ^ 2 - 0 - 0‖ := by simp
              _ ≤ ‖h‖ * ‖h‖ := hbound h
              _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (le_of_lt hh) (norm_nonneg h)
      exact hderiv.differentiableAt
    · have hderiv_eq : deriv (fun s : ℝ => (max 0 s) ^ 2) = fun t : ℝ => 2 * max 0 t := by
        funext t
        by_cases ht : 0 < t
        · have heq : (fun s : ℝ => (max 0 s) ^ 2) =ᶠ[nhds t] (fun s : ℝ => s ^ 2) := by
            filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds ht] with s hs
            rw [max_eq_right (le_of_lt (show (0 : ℝ) < s from hs))]
          rw [max_eq_right (le_of_lt ht)]
          exact (heq.deriv_eq).trans (by simp [(hasDerivAt_pow 2 t).deriv])
        · by_cases ht0 : t < 0
          · have heq : (fun s : ℝ => (max 0 s) ^ 2) =ᶠ[nhds t] (fun _ : ℝ => (0 : ℝ)) := by
              filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds ht0] with s hs
              rw [max_eq_left (le_of_lt (show s < (0 : ℝ) from hs))]; ring
            rw [max_eq_left (le_of_lt ht0), mul_zero]
            exact (heq.deriv_eq).trans (hasDerivAt_const t (0 : ℝ)).deriv
          · have hteq : t = 0 := le_antisymm (not_lt.mp ht) (not_lt.mp ht0)
            subst hteq
            rw [max_self, mul_zero]
            have hd : HasDerivAt (fun s : ℝ => (max 0 s) ^ 2) 0 0 := by
              rw [hasDerivAt_iff_isLittleO_nhds_zero]
              refine Asymptotics.IsLittleO.of_bound ?_
              intro c hc
              filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
              rw [Metric.mem_ball, dist_zero_right] at hh
              have hbound : ‖(max 0 h) ^ 2‖ ≤ ‖h‖ * ‖h‖ := by
                simp only [Real.norm_eq_abs, abs_sq]
                by_cases hh' : 0 ≤ h
                · rw [max_eq_right hh', sq, abs_of_nonneg hh']
                · rw [max_eq_left (le_of_lt (not_le.mp hh'))]; simp [mul_self_nonneg]
              calc ‖(max 0 (0 + h)) ^ 2 - (max 0 (0 : ℝ)) ^ 2 - h • (0 : ℝ)‖
                  = ‖(max 0 h) ^ 2‖ := by simp
                _ ≤ ‖h‖ * ‖h‖ := hbound
                _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (le_of_lt hh) (norm_nonneg h)
            exact hd.deriv
      rw [hderiv_eq]
      exact continuous_const.mul ((continuous_const (y := (0 : ℝ))).max continuous_id)
  have hshift : ContDiff ℝ 1 (fun v : ℝ => v - ((N - 1 : ℕ) : ℝ) / (N : ℝ)) :=
    contDiff_id.sub contDiff_const
  exact hbase.comp hshift

end CvitanicGenN
