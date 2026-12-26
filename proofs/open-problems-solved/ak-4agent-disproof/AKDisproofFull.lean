import Mathlib

/-!
# Full Self-Contained Disproof of Uniqueness for Anthropelos & Kardaras (2017)

Paper: Michail Anthropelos and Constantinos Kardaras, "Equilibrium in Risk-Sharing Games",
Finance and Stochastics 21(3):815–865 (2017); arXiv:1412.4208v3 (8 Jul 2016),
Propositions 3.5–3.6 and Section 3.4, p. 27.

This file gives a completely self-contained, zero-`sorry`, zero-warning Lean 4.36.0 proof
of **actual non-uniqueness** of Nash risk-sharing equilibrium for an explicit, exact rational,
ℤ₂-symmetric 4-agent, 3-state CARA game `(delta, Cstar, Qstar)`:

```lean
theorem ak_4agent_3state_nonuniqueness :
    ∃ z1 z2 z3 : Fin 4 → ℝ,
      z1 ≠ z2 ∧ z2 ≠ z3 ∧ z1 ≠ z3 ∧
      IsNashEq z1 ∧ IsNashEq z2 ∧ IsNashEq z3
```

where `IsNashEq z` directly encodes the printed Propositions 3.5–3.6 equations:
1. `∑ i, z i = 0` (`z ∈ Δ₄`),
2. `C i w > -deltaNeg i` (strict interior feasibility),
3. `∑ i, C i w = 0` (market clearing in every state),
4. `q w > 0` and `∑ w, q w = 1` (valid pricing measure),
5. `C i w + δ_i log(1 + C i w / δ_{-i}) = z i + C^* i w + δ_i ∑_j λ_j log(1 + C j w / δ_{-j})` (Prop. 3.5),
6. `q w = Q^* w exp(-∑_j λ_j log(1 + C j w / δ_{-j})) / ∑_{w'} Q^* w' exp(-∑_j λ_j log(1 + C j w' / δ_{-j}))` (Prop. 3.6),
7. `∑ w, q w * C i w = 0` (equilibrium zero-mean condition `E^{Q(z)}[C_i(z)] = 0`).

## Proof Method
Under ℤ₂-symmetry (agents 1 ↔ 3, states 1 ↔ 2), parameterizing by the pricing-measure ratio
`r = q_1 / q_0 > 0` reduces the full 4-agent, 3-state equilibrium system to a single
1D continuous scalar function `g(r) = 0`:
- `u_0(r), u_2(r)` uniquely solve the strictly decreasing agent-0 and agent-2 equations;
- `S_1(r) = -(u_0(r) + u_2(r))` gives `c_{1,0}(r) = -r S_1(r)`;
- `v(r)` uniquely solves the strictly increasing agent-1 state-1/state-2 equation;
- `g(r) = (c_{1,0} + δ_1 log(1 + c_{1,0}/δ_{-1})) - (v + δ_1 log(1 + v/δ_{-1})) - K_1 + δ_1 (L - log r)`.

All three equilibria lie in pairwise-disjoint `r`-sets:
- `r^(2) ∈ [21/25, 43/50]` (IVT: `g(21/25) > 0 > g(43/50)`), with `z_0^(2) < 0`;
- `r^(1) = 16501/16998` (exact rational equilibrium `z^(1) = 0`);
- `r^(3) ∈ [3327/1000, 8319/2500]` (IVT: `g(3327/1000) > 0 > g(8319/2500)`), with `z_0^(3) > 0`.

All `Real.log` numerical bounds are proved from first principles using the elementary
`arctanh` series remainder inequality and `log (2^k * y) = k * log 2 + log y`.
-/

namespace AKDisproofFull

open Real Finset

/-! ## Part 1: Elementary Self-Contained `Real.log` Bounds via `arctanh` -/

/-- Partial sum of `∑_{k < N} t^(2k+1)/(2k+1)`. -/
noncomputable def atanhSum (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)

lemma hasDerivAt_atanhSum (N : ℕ) (t : ℝ) :
    HasDerivAt (atanhSum N) (∑ k ∈ range N, t ^ (2 * k)) t := by
  unfold atanhSum
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t :=
    hasDerivAt_pow (2 * k + 1) t
  have h2 := h1.div_const (2 * k + 1 : ℝ)
  convert h2 using 1
  push_cast
  have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]

lemma sum_even_pow_eq (N : ℕ) (t : ℝ) (ht : t ^ 2 ≠ 1) :
    ∑ k ∈ range N, t ^ (2 * k) = (1 - t ^ (2 * N)) / (1 - t ^ 2) := by
  have hne : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have h : (∑ k ∈ range N, (t ^ 2) ^ k) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hpow : ∀ k : ℕ, t ^ (2 * k) = (t ^ 2) ^ k := fun k => by rw [pow_mul]
  simp_rw [hpow]
  rw [eq_div_iff hne]
  exact h

lemma hasDerivAt_log_ratio (t : ℝ) (ht : |t| < 1) :
    HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have h1 : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have h2 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hdiv : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    hnum.div hden h2.ne'
  have hpos : (1 + t) / (1 - t) ≠ 0 := (div_pos h1 h2).ne'
  have hlog := hdiv.log hpos
  convert hlog using 1
  have h12 : 1 - t ^ 2 ≠ 0 := by
    have : t ^ 2 < 1 := by nlinarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
    linarith
  field_simp [h1.ne', h2.ne', h12]
  ring

/-- Lower bound: `2 * atanhSum N t ≤ log ((1 + t) / (1 - t))` for `0 ≤ t < 1`. -/
lemma log_ratio_lower (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * atanhSum N t ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * atanhSum N x
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro x hx
      have hxabs : |x| < 1 := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
      exact ((hasDerivAt_log_ratio x hxabs).sub
        ((hasDerivAt_atanhSum N x).const_mul 2)).continuousAt.continuousWithinAt
    · intro x hx
      have hxabs : |x| < 1 := by
        rw [interior_Icc] at hx
        rw [abs_of_nonneg (le_of_lt hx.1)]; linarith [hx.2]
      exact ((hasDerivAt_log_ratio x hxabs).sub
        ((hasDerivAt_atanhSum N x).const_mul 2)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx1 : x < 1 := by linarith [hx.2]
      have hxabs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
      have hd : HasDerivAt f (2 / (1 - x ^ 2) - 2 * ∑ k ∈ range N, x ^ (2 * k)) x :=
        (hasDerivAt_log_ratio x hxabs).sub ((hasDerivAt_atanhSum N x).const_mul 2)
      rw [hd.deriv]
      have hx2 : x ^ 2 < 1 := by nlinarith
      rw [sum_even_pow_eq N x hx2.ne]
      have hden : 0 < 1 - x ^ 2 := by linarith
      have hpow : 0 ≤ x ^ (2 * N) := pow_nonneg hx0 _
      have heq : 2 / (1 - x ^ 2) - 2 * ((1 - x ^ (2 * N)) / (1 - x ^ 2)) =
          2 * x ^ (2 * N) / (1 - x ^ 2) := by ring
      rw [heq]
      positivity
  have h0 : f 0 = 0 := by simp [f, atanhSum]
  have hle : f 0 ≤ f t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [h0] at hle
  dsimp [f] at hle
  linarith

/-- Upper bound: `log ((1 + t) / (1 - t)) ≤ 2 * (atanhSum N t + t^(2N+1) / ((2N+1)*(1 - t^2)))`
    for `0 ≤ t < 1`. -/
lemma log_ratio_upper (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (atanhSum N t + t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2))) := by
  -- Use f(x) = 2 * (atanhSum N x + x^(2N+1) / ((2N+1)*(1 - x^2))) - log((1+x)/(1-x))
  -- Derivative: 2 * x^(2N) / (1 - x^2) * [ (2*x^2) / ((2N+1)*(1-x^2)) ] ≥ 0!
  let f : ℝ → ℝ := fun x =>
    2 * (atanhSum N x + x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2))) -
    Real.log ((1 + x) / (1 - x))
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro x hx
      have hx1 : x < 1 := by linarith [hx.2]
      have hx2 : x ^ 2 < 1 := by nlinarith [hx.1]
      have hxabs : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx1
      have hden_ne : (2 * N + 1 : ℝ) * (1 - x ^ 2) ≠ 0 :=
        mul_ne_zero (by positivity) (by linarith)
      have hrem : HasDerivAt (fun y : ℝ => y ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - y ^ 2)))
          (((2 * N + 1 : ℕ) * x ^ (2 * N) * ((2 * N + 1 : ℝ) * (1 - x ^ 2)) -
            x ^ (2 * N + 1) * ((2 * N + 1 : ℝ) * (-(2 * x)))) /
            ((2 * N + 1 : ℝ) * (1 - x ^ 2)) ^ 2) x :=
        (hasDerivAt_pow (2 * N + 1) x).div
          (((hasDerivAt_pow 2 x).const_sub 1).const_mul (2 * N + 1 : ℝ) |>.congr_deriv (by ring))
          hden_ne
      exact (((hasDerivAt_atanhSum N x).add hrem).const_mul 2 |>.sub
        (hasDerivAt_log_ratio x hxabs)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx1 : x < 1 := by linarith [hx.2]
      have hx2 : x ^ 2 < 1 := by nlinarith
      have hxabs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
      have hden_ne : (2 * N + 1 : ℝ) * (1 - x ^ 2) ≠ 0 :=
        mul_ne_zero (by positivity) (by linarith)
      have hrem : HasDerivAt (fun y : ℝ => y ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - y ^ 2)))
          (((2 * N + 1 : ℕ) * x ^ (2 * N) * ((2 * N + 1 : ℝ) * (1 - x ^ 2)) -
            x ^ (2 * N + 1) * ((2 * N + 1 : ℝ) * (-(2 * x)))) /
            ((2 * N + 1 : ℝ) * (1 - x ^ 2)) ^ 2) x :=
        (hasDerivAt_pow (2 * N + 1) x).div
          (((hasDerivAt_pow 2 x).const_sub 1).const_mul (2 * N + 1 : ℝ) |>.congr_deriv (by ring))
          hden_ne
      exact (((hasDerivAt_atanhSum N x).add hrem).const_mul 2 |>.sub
        (hasDerivAt_log_ratio x hxabs)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx1 : x < 1 := by linarith [hx.2]
      have hx2 : x ^ 2 < 1 := by nlinarith
      have hxabs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
      have hden_pos : 0 < 1 - x ^ 2 := by linarith
      have hN_pos : 0 < (2 * N + 1 : ℝ) := by positivity
      have hden_ne : (2 * N + 1 : ℝ) * (1 - x ^ 2) ≠ 0 := (mul_pos hN_pos hden_pos).ne'
      have hrem : HasDerivAt (fun y : ℝ => y ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - y ^ 2)))
          (((2 * N + 1 : ℕ) * x ^ (2 * N) * ((2 * N + 1 : ℝ) * (1 - x ^ 2)) -
            x ^ (2 * N + 1) * ((2 * N + 1 : ℝ) * (-(2 * x)))) /
            ((2 * N + 1 : ℝ) * (1 - x ^ 2)) ^ 2) x :=
        (hasDerivAt_pow (2 * N + 1) x).div
          (((hasDerivAt_pow 2 x).const_sub 1).const_mul (2 * N + 1 : ℝ) |>.congr_deriv (by ring))
          hden_ne
      have hd : HasDerivAt f
          (2 * (∑ k ∈ range N, x ^ (2 * k) +
            ((2 * N + 1 : ℕ) * x ^ (2 * N) * ((2 * N + 1 : ℝ) * (1 - x ^ 2)) -
              x ^ (2 * N + 1) * ((2 * N + 1 : ℝ) * (-(2 * x)))) /
              ((2 * N + 1 : ℝ) * (1 - x ^ 2)) ^ 2) -
            2 / (1 - x ^ 2)) x :=
        ((hasDerivAt_atanhSum N x).add hrem).const_mul 2 |>.sub (hasDerivAt_log_ratio x hxabs)
      rw [hd.deriv, sum_even_pow_eq N x hx2.ne]
      have heq : 2 * ((1 - x ^ (2 * N)) / (1 - x ^ 2) +
            ((2 * N + 1 : ℕ) * x ^ (2 * N) * ((2 * N + 1 : ℝ) * (1 - x ^ 2)) -
              x ^ (2 * N + 1) * ((2 * N + 1 : ℝ) * (-(2 * x)))) /
              ((2 * N + 1 : ℝ) * (1 - x ^ 2)) ^ 2) -
            2 / (1 - x ^ 2) =
          4 * x ^ (2 * N + 2) / ((2 * N + 1 : ℝ) * (1 - x ^ 2) ^ 2) := by
        push_cast
        have hp : x ^ (2 * N + 2) = x ^ (2 * N) * x ^ 2 := by rw [pow_add]
        have hp1 : x ^ (2 * N + 1) = x ^ (2 * N) * x := by rw [pow_succ]
        rw [hp, hp1]
        field_simp [hden_pos.ne', hN_pos.ne']
        ring
      rw [heq]
      positivity
  have h0 : f 0 = 0 := by simp [f, atanhSum]
  have hle : f 0 ≤ f t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [h0] at hle
  dsimp [f] at hle
  linarith

lemma log_lower_of_ge_one (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    2 * atanhSum N ((x - 1) / (x + 1)) ≤ Real.log x := by
  have hxpos : 0 < x + 1 := by linarith
  have ht0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (le_of_lt hxpos)
  have ht1 : (x - 1) / (x + 1) < 1 := (div_lt_one hxpos).mpr (by linarith)
  have h := log_ratio_lower N ht0 ht1
  have heq : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp [hxpos.ne']
    ring
  rwa [heq] at h

lemma log_upper_of_ge_one (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤
      2 * (atanhSum N ((x - 1) / (x + 1)) +
        ((x - 1) / (x + 1)) ^ (2 * N + 1) /
          ((2 * N + 1 : ℝ) * (1 - ((x - 1) / (x + 1)) ^ 2))) := by
  have hxpos : 0 < x + 1 := by linarith
  have ht0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (le_of_lt hxpos)
  have ht1 : (x - 1) / (x + 1) < 1 := (div_lt_one hxpos).mpr (by linarith)
  have h := log_ratio_upper N ht0 ht1
  have heq : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp [hxpos.ne']
    ring
  rwa [heq] at h

/-- Factor `x = 2^k * y` to reduce `log x` to `k * log 2 + log y`. -/
lemma log_eq_zpow_two_mul {x y : ℝ} (k : ℤ) (hy : 0 < y) (h : x = (2 : ℝ) ^ k * y) :
    Real.log x = (k : ℝ) * Real.log 2 + Real.log y := by
  rw [h, Real.log_mul (zpow_ne_zero k (by norm_num)) hy.ne', Real.log_zpow]

lemma log_bounds_of_ge_one (N : ℕ) {x lo hi : ℝ} (hx : 1 ≤ x)
    (hlo : lo ≤ 2 * atanhSum N ((x - 1) / (x + 1)))
    (hhi : 2 * (atanhSum N ((x - 1) / (x + 1)) +
      ((x - 1) / (x + 1)) ^ (2 * N + 1) /
        ((2 * N + 1 : ℝ) * (1 - ((x - 1) / (x + 1)) ^ 2))) ≤ hi) :
    lo ≤ Real.log x ∧ Real.log x ≤ hi :=
  ⟨hlo.trans (log_lower_of_ge_one N hx), (log_upper_of_ge_one N hx).trans hhi⟩

/-! ## Part 2: Exact Game Parameters and Prop. 3.5–3.6 Nash Equilibrium Definition -/

/-- Risk tolerances `δ = (1/100, 1/100, 97/100, 1/100)`. -/
noncomputable def delta : Fin 4 → ℝ
  | 0 => 1 / 100
  | 1 => 1 / 100
  | 2 => 97 / 100
  | 3 => 1 / 100

/-- Complementary risk tolerance `δ_{-i} = (∑ j, δ_j) - δ_i`. -/
noncomputable def deltaNeg (i : Fin 4) : ℝ := (∑ j : Fin 4, delta j) - delta i

/-- Normalized weights `λ_i = δ_i / ∑ j, δ_j`. -/
noncomputable def lam (i : Fin 4) : ℝ := delta i / ∑ j : Fin 4, delta j

lemma delta_sum : ∑ i : Fin 4, delta i = 1 := by
  norm_num [Fin.sum_univ_four, delta]

lemma delta_pos (i : Fin 4) : 0 < delta i := by
  fin_cases i <;> norm_num [delta]

lemma deltaNeg_eq (i : Fin 4) : deltaNeg i = 1 - delta i := by
  simp [deltaNeg, delta_sum]

lemma deltaNeg_pos (i : Fin 4) : 0 < deltaNeg i := by
  rw [deltaNeg_eq]; fin_cases i <;> norm_num [delta]

lemma lam_eq_delta (i : Fin 4) : lam i = delta i := by
  simp [lam, delta_sum]

/-- Equilibrium pricing measure `q^(1) = (8499/25000, 16501/50000, 16501/50000)`. -/
noncomputable def q1 : Fin 3 → ℝ
  | 0 => 8499 / 25000
  | 1 => 16501 / 50000
  | 2 => 16501 / 50000

/-- Exact equilibrium allocation `C^(1)` at `z^(1) = 0`. -/
noncomputable def C1 : Fin 4 → Fin 3 → ℝ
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

lemma q1_pos (w : Fin 3) : 0 < q1 w := by
  fin_cases w <;> norm_num [q1]

lemma q1_sum : ∑ w : Fin 3, q1 w = 1 := by
  norm_num [Fin.sum_univ_three, q1]

lemma C1_feasible (i : Fin 4) (w : Fin 3) : -deltaNeg i < C1 i w := by
  fin_cases i <;> fin_cases w <;> norm_num [C1, deltaNeg_eq, delta]

lemma C1_clearing (w : Fin 3) : ∑ i : Fin 4, C1 i w = 0 := by
  fin_cases w <;> norm_num [Fin.sum_univ_four, C1]

lemma C1_zero_mean (i : Fin 4) : ∑ w : Fin 3, q1 w * C1 i w = 0 := by
  fin_cases i <;> norm_num [Fin.sum_univ_three, q1, C1]

/-- Log-utility term `y^(1)_{i,w} = log(1 + C^(1)_{i,w} / δ_{-i})`. -/
noncomputable def y1 (i : Fin 4) (w : Fin 3) : ℝ :=
  Real.log (1 + C1 i w / deltaNeg i)

/-- Weighted average log-utility `ȳ^(1)_w = ∑_j λ_j y^(1)_{j,w}`. -/
noncomputable def ybar1 (w : Fin 3) : ℝ :=
  ∑ j : Fin 4, lam j * y1 j w

/-- Initial endowment `C^*_{i,w}` realizing `z^(1) = 0` as a Nash equilibrium. -/
noncomputable def Cstar (i : Fin 4) (w : Fin 3) : ℝ :=
  C1 i w + delta i * (y1 i w - ybar1 w)

/-- Reference probability measure `Q^*_w ∝ q^(1)_w exp(ȳ^(1)_w)`. -/
noncomputable def Qstar (w : Fin 3) : ℝ :=
  q1 w * Real.exp (ybar1 w) / ∑ w' : Fin 3, q1 w' * Real.exp (ybar1 w')

lemma Qstar_pos (w : Fin 3) : 0 < Qstar w := by
  unfold Qstar
  apply div_pos
  · exact mul_pos (q1_pos w) (Real.exp_pos _)
  · exact Finset.sum_pos (fun w' _ => mul_pos (q1_pos w') (Real.exp_pos _)) Finset.univ_nonempty

/-- Exact Nash risk-sharing equilibrium predicate matching Anthropelos & Kardaras (2017),
    Propositions 3.5–3.6 (`arXiv:1412.4208v3`, Sec. 3.4, p. 27). -/
def IsNashEq (z : Fin 4 → ℝ) : Prop :=
  (∑ i : Fin 4, z i = 0) ∧
  ∃ (C : Fin 4 → Fin 3 → ℝ) (q : Fin 3 → ℝ),
    (∀ i w, -deltaNeg i < C i w) ∧
    (∀ w, ∑ i : Fin 4, C i w = 0) ∧
    (∀ w, 0 < q w) ∧
    (∑ w, q w = 1) ∧
    (∀ i w,
      C i w + delta i * Real.log (1 + C i w / deltaNeg i) =
        z i + Cstar i w +
          delta i * ∑ j : Fin 4, lam j * Real.log (1 + C j w / deltaNeg j)) ∧
    (∀ w,
      q w =
        Qstar w * Real.exp (- ∑ j : Fin 4, lam j * Real.log (1 + C j w / deltaNeg j)) /
          ∑ w' : Fin 3,
            Qstar w' * Real.exp (- ∑ j : Fin 4, lam j * Real.log (1 + C j w' / deltaNeg j))) ∧
    (∀ i, ∑ w : Fin 3, q w * C i w = 0)

/-! ### Equilibrium 1: Exact rational equilibrium `z^(1) = 0` -/

theorem isNashEq_z1 : IsNashEq 0 := by
  refine ⟨by simp, C1, q1, C1_feasible, C1_clearing, q1_pos, q1_sum, ?_, ?_, C1_zero_mean⟩
  · intro i w
    change C1 i w + delta i * y1 i w = 0 + Cstar i w + delta i * ybar1 w
    unfold Cstar; ring
  · intro w
    have hZ_pos : 0 < ∑ w' : Fin 3, q1 w' * Real.exp (ybar1 w') :=
      Finset.sum_pos (fun w' _ => mul_pos (q1_pos w') (Real.exp_pos _)) Finset.univ_nonempty
    have hterm : ∀ w' : Fin 3,
        Qstar w' * Real.exp (- ∑ j : Fin 4, lam j * Real.log (1 + C1 j w' / deltaNeg j)) =
        q1 w' / ∑ w'' : Fin 3, q1 w'' * Real.exp (ybar1 w'') := by
      intro w'
      change (q1 w' * Real.exp (ybar1 w') / ∑ w'' : Fin 3, q1 w'' * Real.exp (ybar1 w'')) *
        Real.exp (- ybar1 w') = _
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    simp_rw [hterm, ← Finset.sum_div, q1_sum]
    field_simp [hZ_pos.ne']

/-! ## Part 3: Verified Rational Bounds on the Game Constants -/

lemma ybar1_symm : ybar1 1 = ybar1 2 := by
  unfold ybar1 y1
  simp only [Fin.sum_univ_four, lam_eq_delta]
  have h0 : C1 0 1 = C1 0 2 := by norm_num [C1]
  have h2 : C1 2 1 = C1 2 2 := by norm_num [C1]
  have h13 : C1 1 1 = C1 3 2 := by norm_num [C1]
  have h31 : C1 3 1 = C1 1 2 := by norm_num [C1]
  have d13 : delta 1 = delta 3 := by norm_num [delta]
  have dn13 : deltaNeg 1 = deltaNeg 3 := by simp [deltaNeg_eq, d13]
  rw [h0, h2, h13, h31, d13, dn13]
  ring

lemma Cstar_symm_0 : Cstar 0 1 = Cstar 0 2 := by
  unfold Cstar y1
  have h : C1 0 1 = C1 0 2 := by norm_num [C1]
  rw [h, ybar1_symm]

lemma Cstar_symm_2 : Cstar 2 1 = Cstar 2 2 := by
  unfold Cstar y1
  have h : C1 2 1 = C1 2 2 := by norm_num [C1]
  rw [h, ybar1_symm]

lemma Cstar_symm_13_0 : Cstar 1 0 = Cstar 3 0 := by
  unfold Cstar y1
  have h : C1 1 0 = C1 3 0 := by norm_num [C1]
  have d13 : delta 1 = delta 3 := by norm_num [delta]
  have dn13 : deltaNeg 1 = deltaNeg 3 := by simp [deltaNeg_eq, d13]
  rw [h, d13, dn13]

lemma Cstar_symm_13_1 : Cstar 1 1 = Cstar 3 2 := by
  unfold Cstar y1
  have h : C1 1 1 = C1 3 2 := by norm_num [C1]
  have d13 : delta 1 = delta 3 := by norm_num [delta]
  have dn13 : deltaNeg 1 = deltaNeg 3 := by simp [deltaNeg_eq, d13]
  rw [h, d13, dn13, ybar1_symm]

lemma Cstar_symm_13_2 : Cstar 1 2 = Cstar 3 1 := by
  unfold Cstar y1
  have h : C1 1 2 = C1 3 1 := by norm_num [C1]
  have d13 : delta 1 = delta 3 := by norm_num [delta]
  have dn13 : deltaNeg 1 = deltaNeg 3 := by simp [deltaNeg_eq, d13]
  rw [h, d13, dn13, ybar1_symm]

lemma Qstar_symm : Qstar 1 = Qstar 2 := by
  unfold Qstar
  have hq : q1 1 = q1 2 := by norm_num [q1]
  rw [hq, ybar1_symm]

/-- Game scalar constants. -/
noncomputable def K0 : ℝ := Cstar 0 0 - Cstar 0 1
noncomputable def K1 : ℝ := Cstar 1 0 - Cstar 1 1
noncomputable def K2 : ℝ := Cstar 2 0 - Cstar 2 1
noncomputable def H1 : ℝ := Cstar 1 1 - Cstar 1 2
noncomputable def Lconst : ℝ := Real.log (q1 1 / q1 0) + (ybar1 1 - ybar1 0)

/-! ### Sharp rational bounds on `log 2` and the 6 base game logs -/

lemma log_two_bounds : (69314718 : ℝ) / 100000000 ≤ Real.log 2 ∧ Real.log 2 ≤ 69314719 / 100000000 := by
  apply log_bounds_of_ge_one 9 (by norm_num)
  · norm_num [atanhSum, Finset.sum_range_succ]
  · norm_num [atanhSum, Finset.sum_range_succ]

lemma log_10000_8499_bounds :
    (16263658 : ℝ) / 100000000 ≤ Real.log (10000 / 8499) ∧
    Real.log (10000 / 8499) ≤ 16263659 / 100000000 := by
  apply log_bounds_of_ge_one 4 (by norm_num)
  · norm_num [atanhSum, Finset.sum_range_succ]
  · norm_num [atanhSum, Finset.sum_range_succ]

lemma log_20000_16501_bounds :
    (19231128 : ℝ) / 100000000 ≤ Real.log (20000 / 16501) ∧
    Real.log (20000 / 16501) ≤ 19231130 / 100000000 := by
  apply log_bounds_of_ge_one 4 (by norm_num)
  · norm_num [atanhSum, Finset.sum_range_succ]
  · norm_num [atanhSum, Finset.sum_range_succ]

lemma log_25600_16501_bounds :
    (43917136 : ℝ) / 100000000 ≤ Real.log (25600 / 16501) ∧
    Real.log (25600 / 16501) ≤ 43917137 / 100000000 := by
  apply log_bounds_of_ge_one 6 (by norm_num)
  · norm_num [atanhSum, Finset.sum_range_succ]
  · norm_num [atanhSum, Finset.sum_range_succ]

lemma log_22450_16501_bounds :
    (30786962 : ℝ) / 100000000 ≤ Real.log (22450 / 16501) ∧
    Real.log (22450 / 16501) ≤ 30786963 / 100000000 := by
  apply log_bounds_of_ge_one 5 (by norm_num)
  · norm_num [atanhSum, Finset.sum_range_succ]
  · norm_num [atanhSum, Finset.sum_range_succ]

lemma log_4150_2833_bounds :
    (38177211 : ℝ) / 100000000 ≤ Real.log (4150 / 2833) ∧
    Real.log (4150 / 2833) ≤ 38177212 / 100000000 := by
  apply log_bounds_of_ge_one 6 (by norm_num)
  · norm_num [atanhSum, Finset.sum_range_succ]
  · norm_num [atanhSum, Finset.sum_range_succ]

lemma log_16501_8499_bounds :
    (66347247 : ℝ) / 100000000 ≤ Real.log (16501 / 8499) ∧
    Real.log (16501 / 8499) ≤ 66347248 / 100000000 := by
  apply log_bounds_of_ge_one 8 (by norm_num)
  · norm_num [atanhSum, Finset.sum_range_succ]
  · norm_num [atanhSum, Finset.sum_range_succ]

lemma y1_00_eq : y1 0 0 = Real.log 2 + Real.log (10000 / 8499) := by
  unfold y1
  have h := log_eq_zpow_two_mul (x := 1 + C1 0 0 / deltaNeg 0) (y := 10000 / 8499) 1 (by norm_num)
    (by norm_num [C1, deltaNeg_eq, delta])
  simpa using h

lemma y1_01_eq : y1 0 1 = -2 * Real.log 2 + Real.log (20000 / 16501) := by
  unfold y1
  have h := log_eq_zpow_two_mul (x := 1 + C1 0 1 / deltaNeg 0) (y := 20000 / 16501) (-2) (by norm_num)
    (by norm_num [C1, deltaNeg_eq, delta])
  simpa using h

lemma y1_10_eq : y1 1 0 = -2 * Real.log 2 + Real.log (10000 / 8499) := by
  unfold y1
  have h := log_eq_zpow_two_mul (x := 1 + C1 1 0 / deltaNeg 1) (y := 10000 / 8499) (-2) (by norm_num)
    (by norm_num [C1, deltaNeg_eq, delta])
  simpa using h

lemma y1_11_eq : y1 1 1 = -8 * Real.log 2 + Real.log (25600 / 16501) := by
  unfold y1
  have h := log_eq_zpow_two_mul (x := 1 + C1 1 1 / deltaNeg 1) (y := 25600 / 16501) (-8) (by norm_num)
    (by norm_num [C1, deltaNeg_eq, delta])
  simpa using h

lemma y1_12_eq : y1 1 2 = Real.log 2 + Real.log (22450 / 16501) := by
  unfold y1
  have h := log_eq_zpow_two_mul (x := 1 + C1 1 2 / deltaNeg 1) (y := 22450 / 16501) 1 (by norm_num)
    (by norm_num [C1, deltaNeg_eq, delta])
  simpa using h

lemma y1_20_eq : y1 2 0 = Real.log 2 + Real.log (4150 / 2833) := by
  unfold y1
  have h := log_eq_zpow_two_mul (x := 1 + C1 2 0 / deltaNeg 2) (y := 4150 / 2833) 1 (by norm_num)
    (by norm_num [C1, deltaNeg_eq, delta])
  simpa using h

lemma y1_21_eq : y1 2 1 = y1 1 1 := by
  unfold y1
  congr 1
  norm_num [C1, deltaNeg_eq, delta]

lemma y1_30_eq : y1 3 0 = y1 1 0 := by
  unfold y1
  norm_num [C1, deltaNeg_eq, delta]

lemma y1_31_eq : y1 3 1 = y1 1 2 := by
  unfold y1
  norm_num [C1, deltaNeg_eq, delta]

lemma log_qratio_eq : Real.log (q1 1 / q1 0) = -Real.log 2 + Real.log (16501 / 8499) := by
  have h := log_eq_zpow_two_mul (x := q1 1 / q1 0) (y := 16501 / 8499) (-1) (by norm_num)
    (by norm_num [q1])
  simpa using h

lemma ybar1_0_eq : ybar1 0 = (1/100) * y1 0 0 + (2/100) * y1 1 0 + (97/100) * y1 2 0 := by
  unfold ybar1
  simp only [Fin.sum_univ_four, lam_eq_delta, y1_30_eq]
  norm_num [delta]; ring

lemma ybar1_1_eq :
    ybar1 1 = (1/100) * y1 0 1 + (1/100) * (y1 1 1 + y1 1 2) + (97/100) * y1 1 1 := by
  unfold ybar1
  simp only [Fin.sum_univ_four, lam_eq_delta, y1_21_eq, y1_31_eq]
  norm_num [delta]; ring

lemma K0_bounds : (19898759 : ℝ) / 10000000 ≤ K0 ∧ K0 ≤ 19898761 / 10000000 := by
  unfold K0 Cstar
  rw [ybar1_0_eq, ybar1_1_eq, y1_00_eq, y1_01_eq, y1_10_eq, y1_11_eq, y1_12_eq, y1_20_eq]
  have h1 := log_two_bounds
  have h2 := log_10000_8499_bounds
  have h3 := log_20000_16501_bounds
  have h4 := log_25600_16501_bounds
  have h5 := log_22450_16501_bounds
  have h6 := log_4150_2833_bounds
  constructor <;> norm_num [C1, delta] <;> linarith

lemma K1_bounds : (263708 : ℝ) / 1000000 ≤ K1 ∧ K1 ≤ 263710 / 1000000 := by
  unfold K1 Cstar
  rw [ybar1_0_eq, ybar1_1_eq, y1_00_eq, y1_01_eq, y1_10_eq, y1_11_eq, y1_12_eq, y1_20_eq]
  have h1 := log_two_bounds
  have h2 := log_10000_8499_bounds
  have h3 := log_20000_16501_bounds
  have h4 := log_25600_16501_bounds
  have h5 := log_22450_16501_bounds
  have h6 := log_4150_2833_bounds
  constructor <;> norm_num [C1, delta] <;> linarith

lemma K2_bounds : (231613 : ℝ) / 1000000 ≤ K2 ∧ K2 ≤ 231615 / 1000000 := by
  unfold K2 Cstar
  rw [ybar1_0_eq, ybar1_1_eq, y1_21_eq, y1_00_eq, y1_01_eq, y1_10_eq, y1_11_eq, y1_12_eq, y1_20_eq]
  have h1 := log_two_bounds
  have h2 := log_10000_8499_bounds
  have h3 := log_20000_16501_bounds
  have h4 := log_25600_16501_bounds
  have h5 := log_22450_16501_bounds
  have h6 := log_4150_2833_bounds
  constructor <;> norm_num [C1, delta] <;> linarith

lemma H1_bounds : (-2748908 : ℝ) / 1000000 ≤ H1 ∧ H1 ≤ -2748906 / 1000000 := by
  unfold H1 Cstar
  rw [ybar1_symm, y1_11_eq, y1_12_eq]
  have h1 := log_two_bounds
  have h4 := log_25600_16501_bounds
  have h5 := log_22450_16501_bounds
  constructor <;> norm_num [C1, delta] <;> linarith

lemma Lconst_bounds : (-6062248 : ℝ) / 1000000 ≤ Lconst ∧ Lconst ≤ -6062245 / 1000000 := by
  unfold Lconst
  rw [log_qratio_eq, ybar1_0_eq, ybar1_1_eq, y1_00_eq, y1_01_eq, y1_10_eq, y1_11_eq, y1_12_eq, y1_20_eq]
  have h1 := log_two_bounds
  have h2 := log_10000_8499_bounds
  have h3 := log_20000_16501_bounds
  have h4 := log_25600_16501_bounds
  have h5 := log_22450_16501_bounds
  have h6 := log_4150_2833_bounds
  have h7 := log_16501_8499_bounds
  constructor <;> linarith

/-! ## Part 4: Generic Unique-Root Continuity Lemma on a Compact Interval -/

/-- If `F : ℝ × ℝ → ℝ` is continuous, strictly decreasing in its second argument on `[lo, hi]`,
    and satisfies `F(t, lo) > 0 > F(t, hi)` for all `t ∈ [a, b]`, then there is a continuous
    function `u : ℝ → ℝ` on `[a, b]` with `u(t) ∈ (lo, hi)` and `F(t, u(t)) = 0`. -/
lemma exists_continuous_root_antitone {a b lo hi : ℝ} (hlo_hi : lo < hi)
    (F : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc lo hi))
    (hanti : ∀ t ∈ Set.Icc a b, StrictAntiOn (F t) (Set.Icc lo hi))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < F t lo)
    (hneg : ∀ t ∈ Set.Icc a b, F t hi < 0) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, u t ∈ Set.Ioo lo hi) ∧
      (∀ t ∈ Set.Icc a b, F t (u t) = 0) := by
  have hex : ∀ t ∈ Set.Icc a b, ∃ y ∈ Set.Ioo lo hi, F t y = 0 := by
    intro t ht
    have hct : ContinuousOn (F t) (Set.Icc lo hi) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨ht, hy⟩)
    obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc' (le_of_lt hlo_hi) hct
      ⟨le_of_lt (hneg t ht), le_of_lt (hpos t ht)⟩
    refine ⟨y, ⟨?_, ?_⟩, hFy⟩
    · exact lt_of_le_of_ne hy.1 (fun heq => by subst heq; linarith [hpos t ht])
    · exact lt_of_le_of_ne hy.2 (fun heq => by subst heq; linarith [hneg t ht])
  classical
  let u : ℝ → ℝ := fun t => if h : t ∈ Set.Icc a b then (hex t h).choose else lo
  have hu_mem : ∀ t ∈ Set.Icc a b, u t ∈ Set.Ioo lo hi := by
    intro t ht; simp only [u, dite_eq_left ht]; exact (hex t ht).choose_spec.1
  have hu_zero : ∀ t ∈ Set.Icc a b, F t (u t) = 0 := by
    intro t ht; simp only [u, dite_eq_left ht]; exact (hex t ht).choose_spec.2
  have hu_cont : ContinuousOn u (Set.Icc a b) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let uL := max lo (u t - ε / 2)
    let uR := min hi (u t + ε / 2)
    have hu_in := hu_mem t ht
    have huL_lt : uL < u t := max_lt hu_in.1 (by linarith)
    have hu_lt_R : u t < uR := lt_min hu_in.2 (by linarith)
    have hFL_pos : 0 < F t uL := by
      rw [← hu_zero t ht]
      exact hanti t ht ⟨le_max_left _ _, le_of_lt (huL_lt.trans hu_in.2)⟩
        ⟨le_of_lt hu_in.1, le_of_lt hu_in.2⟩ huL_lt
    have hFR_neg : F t uR < 0 := by
      rw [← hu_zero t ht]
      exact hanti t ht ⟨le_of_lt hu_in.1, le_of_lt hu_in.2⟩
        ⟨le_of_lt (hu_in.1.trans hu_lt_R), min_le_left _ _⟩ hu_lt_R
    have huL_mem : uL ∈ Set.Icc lo hi := ⟨le_max_left _ _, le_of_lt (huL_lt.trans hu_in.2)⟩
    have huR_mem : uR ∈ Set.Icc lo hi := ⟨le_of_lt (hu_in.1.trans hu_lt_R), min_le_left _ _⟩
    have hctL : ContinuousWithinAt (fun s => F s uL) (Set.Icc a b) t :=
      ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => F p.1 p.2) (f := fun s : ℝ => (s, uL))
        (hcont (t, uL) ⟨ht, huL_mem⟩)
        (continuousWithinAt_id.prodMk continuousWithinAt_const)
        (fun s hs => ⟨hs, huL_mem⟩)
    have hctR : ContinuousWithinAt (fun s => F s uR) (Set.Icc a b) t :=
      ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => F p.1 p.2) (f := fun s : ℝ => (s, uR))
        (hcont (t, uR) ⟨ht, huR_mem⟩)
        (continuousWithinAt_id.prodMk continuousWithinAt_const)
        (fun s hs => ⟨hs, huR_mem⟩)
    rw [Metric.continuousWithinAt_iff] at hctL hctR
    obtain ⟨δL, hδL, hL⟩ := hctL (F t uL) hFL_pos
    obtain ⟨δR, hδR, hR⟩ := hctR (-F t uR) (neg_pos.mpr hFR_neg)
    refine ⟨min δL δR, lt_min hδL hδR, fun s hs hdist => ?_⟩
    have hFsL : 0 < F s uL := by
      have := hL hs (lt_of_lt_of_le hdist (min_le_left _ _))
      rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
    have hFsR : F s uR < 0 := by
      have := hR hs (lt_of_lt_of_le hdist (min_le_right _ _))
      rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    have hs_mem := hu_mem s hs
    have hus_gt : uL < u s := by
      by_contra hle; push Not at hle
      have := (hanti s hs).antitoneOn
        ⟨le_of_lt hs_mem.1, le_of_lt hs_mem.2⟩
        ⟨le_max_left _ _, le_of_lt (huL_lt.trans hu_in.2)⟩ hle
      linarith [hu_zero s hs]
    have hus_lt : u s < uR := by
      by_contra hle; push Not at hle
      have := (hanti s hs).antitoneOn
        ⟨le_of_lt (hu_in.1.trans hu_lt_R), min_le_left _ _⟩
        ⟨le_of_lt hs_mem.1, le_of_lt hs_mem.2⟩ hle
      linarith [hu_zero s hs]
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_right lo (u t - ε / 2)]
    · linarith [min_le_right hi (u t + ε / 2)]
  exact ⟨u, hu_cont, hu_mem, hu_zero⟩

/-- Strictly increasing version, obtained by negating `F`. -/
lemma exists_continuous_root_mono {a b lo hi : ℝ} (hlo_hi : lo < hi)
    (F : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc lo hi))
    (hmono : ∀ t ∈ Set.Icc a b, StrictMonoOn (F t) (Set.Icc lo hi))
    (hneg : ∀ t ∈ Set.Icc a b, F t lo < 0)
    (hpos : ∀ t ∈ Set.Icc a b, 0 < F t hi) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, u t ∈ Set.Ioo lo hi) ∧
      (∀ t ∈ Set.Icc a b, F t (u t) = 0) := by
  obtain ⟨u, hc, hm, hz⟩ := exists_continuous_root_antitone hlo_hi (fun t y => -F t y)
    hcont.neg
    (fun t ht => (hmono t ht).neg)
    (fun t ht => neg_pos.mpr (hneg t ht))
    (fun t ht => neg_lt_zero.mpr (hpos t ht))
  exact ⟨u, hc, hm, fun t ht => neg_eq_zero.mp (hz t ht)⟩

/-! ## Part 5: The 1D ℤ₂-Symmetric Reduction Theorem -/

/-- Agent `i ∈ {0, 2}` residual: `f_i(r, u) = 0`. -/
noncomputable def fAgent (i : Fin 4) (K : ℝ) (r u : ℝ) : ℝ :=
  -2 * r * u + delta i * Real.log (1 - 2 * r * u / deltaNeg i) -
  u - delta i * Real.log (1 + u / deltaNeg i) - (K - delta i * (Lconst - Real.log r))

/-- Agent 1 state-1/state-2 residual: `h(S1, v) = 0`. -/
noncomputable def hAgent1 (S1 v : ℝ) : ℝ :=
  v + delta 1 * Real.log (1 + v / deltaNeg 1) -
  (S1 - v) - delta 1 * Real.log (1 + (S1 - v) / deltaNeg 1) - H1

/-- Scalar equilibrium equation `g(r, c10, v) = 0`. -/
noncomputable def gVal (r c10 v : ℝ) : ℝ :=
  c10 + delta 1 * Real.log (1 + c10 / deltaNeg 1) -
  (v + delta 1 * Real.log (1 + v / deltaNeg 1)) - K1 + delta 1 * (Lconst - Real.log r)

lemma fAgent_strictAntiOn (i : Fin 4) (K : ℝ) {r lo hi : ℝ} (hr : 0 < r)
    (hlo : -deltaNeg i < lo) (hhi : 2 * r * hi < deltaNeg i) :
    StrictAntiOn (fAgent i K r) (Set.Icc lo hi) := by
  intro x hx y hy hxy
  unfold fAgent
  have hdn : 0 < deltaNeg i := deltaNeg_pos i
  have hd : 0 < delta i := delta_pos i
  have h1x : 0 < 1 - 2 * r * x / deltaNeg i := by
    rw [sub_pos, div_lt_one hdn]; nlinarith [hx.2]
  have h1y : 0 < 1 - 2 * r * y / deltaNeg i := by
    rw [sub_pos, div_lt_one hdn]; nlinarith [hy.2]
  have h2x : 0 < 1 + x / deltaNeg i := by
    have : -1 < x / deltaNeg i := by rw [lt_div_iff₀ hdn]; linarith [hx.1]
    linarith
  have h2y : 0 < 1 + y / deltaNeg i := by
    have : -1 < y / deltaNeg i := by rw [lt_div_iff₀ hdn]; linarith [hy.1]
    linarith
  have hlog1 : Real.log (1 - 2 * r * y / deltaNeg i) < Real.log (1 - 2 * r * x / deltaNeg i) :=
    Real.log_lt_log h1y (by
      have : 2 * r * x / deltaNeg i < 2 * r * y / deltaNeg i :=
        div_lt_div_of_pos_right (by nlinarith) hdn
      linarith)
  have hlog2 : Real.log (1 + x / deltaNeg i) < Real.log (1 + y / deltaNeg i) :=
    Real.log_lt_log h2x (by
      have : x / deltaNeg i < y / deltaNeg i := div_lt_div_of_pos_right hxy hdn
      linarith)
  nlinarith

lemma hAgent1_strictMonoOn {S1 lo hi : ℝ}
    (hlo : -deltaNeg 1 < lo) (hhi : hi < S1 + deltaNeg 1) :
    StrictMonoOn (hAgent1 S1) (Set.Icc lo hi) := by
  intro x hx y hy hxy
  unfold hAgent1
  have hdn : 0 < deltaNeg 1 := deltaNeg_pos 1
  have hd : 0 < delta 1 := delta_pos 1
  have h1x : 0 < 1 + x / deltaNeg 1 := by
    have : -1 < x / deltaNeg 1 := by rw [lt_div_iff₀ hdn]; linarith [hx.1]
    linarith
  have h1y : 0 < 1 + y / deltaNeg 1 := by
    have : -1 < y / deltaNeg 1 := by rw [lt_div_iff₀ hdn]; linarith [hy.1]
    linarith
  have h2x : 0 < 1 + (S1 - x) / deltaNeg 1 := by
    have : -1 < (S1 - x) / deltaNeg 1 := by rw [lt_div_iff₀ hdn]; linarith [hx.2]
    linarith
  have h2y : 0 < 1 + (S1 - y) / deltaNeg 1 := by
    have : -1 < (S1 - y) / deltaNeg 1 := by rw [lt_div_iff₀ hdn]; linarith [hy.2]
    linarith
  have hlog1 : Real.log (1 + x / deltaNeg 1) < Real.log (1 + y / deltaNeg 1) :=
    Real.log_lt_log h1x (by
      have : x / deltaNeg 1 < y / deltaNeg 1 := div_lt_div_of_pos_right hxy hdn
      linarith)
  have hlog2 : Real.log (1 + (S1 - y) / deltaNeg 1) < Real.log (1 + (S1 - x) / deltaNeg 1) :=
    Real.log_lt_log h2y (by
      have : (S1 - y) / deltaNeg 1 < (S1 - x) / deltaNeg 1 :=
        div_lt_div_of_pos_right (by linarith) hdn
      linarith)
  nlinarith

/-- Any feasible ℤ₂-symmetric solution `(r, u0, u2, v)` with `f0 = f2 = h = g = 0`
    induces a genuine Nash equilibrium `z ∈ Δ₄` with `z 0 = -2 r u0 + δ_0 (y_{0,0} - ȳ_0) - C^*_{0,0}`. -/
lemma isNashEq_of_z2_root {r u0 u2 v : ℝ} (hr : 0 < r)
    (hu0_lo : -deltaNeg 0 < u0) (hu0_hi : 2 * r * u0 < deltaNeg 0)
    (hu2_lo : -deltaNeg 2 < u2) (hu2_hi : 2 * r * u2 < deltaNeg 2)
    (hc10_lo : -deltaNeg 1 < -r * (-(u0 + u2)))
    (hv_lo : -deltaNeg 1 < v) (hw_lo : -deltaNeg 1 < -(u0 + u2) - v)
    (hf0 : fAgent 0 K0 r u0 = 0)
    (hf2 : fAgent 2 K2 r u2 = 0)
    (hh : hAgent1 (-(u0 + u2)) v = 0)
    (hg : gVal r (-r * (-(u0 + u2))) v = 0) :
    ∃ z : Fin 4 → ℝ,
      IsNashEq z ∧
      z 0 = -2 * r * u0 +
        delta 0 * (Real.log (1 - 2 * r * u0 / deltaNeg 0) -
          (delta 0 * Real.log (1 - 2 * r * u0 / deltaNeg 0) +
            2 * delta 1 * Real.log (1 + (-r * (-(u0 + u2))) / deltaNeg 1) +
            delta 2 * Real.log (1 - 2 * r * u2 / deltaNeg 2))) -
        Cstar 0 0 := by
  let S1 : ℝ := -(u0 + u2)
  let c10 : ℝ := -r * S1
  let wv : ℝ := S1 - v
  let C : Fin 4 → Fin 3 → ℝ := fun i w =>
    match i, w with
    | 0, 0 => -2 * r * u0
    | 0, 1 => u0
    | 0, 2 => u0
    | 1, 0 => c10
    | 1, 1 => v
    | 1, 2 => wv
    | 2, 0 => -2 * r * u2
    | 2, 1 => u2
    | 2, 2 => u2
    | 3, 0 => c10
    | 3, 1 => wv
    | 3, 2 => v
  let q : Fin 3 → ℝ := fun w =>
    match w with
    | 0 => 1 / (1 + 2 * r)
    | 1 => r / (1 + 2 * r)
    | 2 => r / (1 + 2 * r)
  let y : Fin 4 → Fin 3 → ℝ := fun i w => Real.log (1 + C i w / deltaNeg i)
  let yb : Fin 3 → ℝ := fun w => ∑ j : Fin 4, lam j * y j w
  let z : Fin 4 → ℝ := fun i => C i 0 + delta i * (y i 0 - yb 0) - Cstar i 0
  have hdn13 : deltaNeg 1 = deltaNeg 3 := by simp [deltaNeg_eq]; norm_num [delta]
  have hd13 : delta 1 = delta 3 := by norm_num [delta]
  -- Feasibility
  have hC_feas : ∀ i w, -deltaNeg i < C i w := by
    intro i w
    fin_cases i <;> fin_cases w <;> dsimp [C]
    · linarith
    · exact hu0_lo
    · exact hu0_lo
    · exact hc10_lo
    · exact hv_lo
    · exact hw_lo
    · linarith
    · exact hu2_lo
    · exact hu2_lo
    · rw [← hdn13]; exact hc10_lo
    · rw [← hdn13]; exact hw_lo
    · rw [← hdn13]; exact hv_lo
  -- Market clearing
  have hC_clear : ∀ w, ∑ i : Fin 4, C i w = 0 := by
    intro w; fin_cases w <;> simp only [Fin.sum_univ_four, C, c10, wv, S1] <;> ring
  -- q positivity & sum
  have h12r : 0 < 1 + 2 * r := by linarith
  have hq_pos : ∀ w, 0 < q w := by
    intro w; fin_cases w <;> dsimp [q] <;> positivity
  have hq_sum : ∑ w : Fin 3, q w = 1 := by
    simp only [Fin.sum_univ_three, q]; field_simp [h12r.ne']; ring
  -- Zero mean
  have hzero_mean : ∀ i, ∑ w : Fin 3, q w * C i w = 0 := by
    intro i
    fin_cases i <;> simp only [Fin.sum_univ_three, q, C, c10, wv, S1] <;>
      field_simp [h12r.ne'] <;> ring
  -- z ∈ Δ₄
  have hz_sum : ∑ i : Fin 4, z i = 0 := by
    simp only [z]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hC_clear 0, zero_add]
    have h1 : ∑ i : Fin 4, delta i * (y i 0 - yb 0) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, delta_sum, one_mul]
      have : yb 0 = ∑ i : Fin 4, delta i * y i 0 := by simp [yb, lam_eq_delta]
      linarith
    have h2 : ∑ i : Fin 4, Cstar i 0 = 0 := by
      unfold Cstar
      rw [Finset.sum_add_distrib, C1_clearing 0, zero_add]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, delta_sum, one_mul]
      have : ybar1 0 = ∑ i : Fin 4, delta i * y1 i 0 := by simp [ybar1, lam_eq_delta]
      linarith
    linarith
  -- yb symmetry: yb 1 = yb 2
  have hyb_symm : yb 1 = yb 2 := by
    simp only [yb, y, Fin.sum_univ_four, lam_eq_delta, C, hd13, hdn13]; ring
  -- Key identity: yb 1 - yb 0 = Lconst - log r!
  have hd_eq : yb 1 - yb 0 = Lconst - Real.log r := by
    have hphi0 : (C 0 0 + delta 0 * y 0 0 - Cstar 0 0) - (C 0 1 + delta 0 * y 0 1 - Cstar 0 1) =
        -delta 0 * (Lconst - Real.log r) := by
      unfold fAgent K0 at hf0
      dsimp [C, y]
      have harg0 : 1 + -2 * r * u0 / deltaNeg 0 = 1 - 2 * r * u0 / deltaNeg 0 := by ring
      rw [harg0]; linarith
    have hphi2 : (C 2 0 + delta 2 * y 2 0 - Cstar 2 0) - (C 2 1 + delta 2 * y 2 1 - Cstar 2 1) =
        -delta 2 * (Lconst - Real.log r) := by
      unfold fAgent K2 at hf2
      dsimp [C, y]
      have harg2 : 1 + -2 * r * u2 / deltaNeg 2 = 1 - 2 * r * u2 / deltaNeg 2 := by ring
      rw [harg2]; linarith
    have hphi1 : (C 1 0 + delta 1 * y 1 0 - Cstar 1 0) - (C 1 1 + delta 1 * y 1 1 - Cstar 1 1) =
        -delta 1 * (Lconst - Real.log r) := by
      unfold gVal K1 at hg
      dsimp [C, y, c10, S1]
      linarith
    have hphi12 : (C 1 1 + delta 1 * y 1 1 - Cstar 1 1) - (C 1 2 + delta 1 * y 1 2 - Cstar 1 2) = 0 := by
      unfold hAgent1 H1 at hh
      dsimp [C, y, wv, S1]
      linarith
    have hphi3 : (C 3 0 + delta 3 * y 3 0 - Cstar 3 0) - (C 3 1 + delta 3 * y 3 1 - Cstar 3 1) =
        -delta 3 * (Lconst - Real.log r) := by
      have hc30 : C 3 0 = C 1 0 := rfl
      have hc31 : C 3 1 = C 1 2 := rfl
      have hy30 : y 3 0 = y 1 0 := by simp [y, hc30, hdn13]
      have hy31 : y 3 1 = y 1 2 := by simp [y, hc31, hdn13]
      rw [hc30, hc31, hy30, hy31, ← Cstar_symm_13_0, ← Cstar_symm_13_2, ← hd13]
      linarith
    have hsum0 : ∑ i : Fin 4, (C i 0 + delta i * y i 0 - Cstar i 0) = yb 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hC_clear 0, zero_add]
      have hCs0 : ∑ i : Fin 4, Cstar i 0 = 0 := by
        unfold Cstar
        rw [Finset.sum_add_distrib, C1_clearing 0, zero_add]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, delta_sum, one_mul]
        have : ybar1 0 = ∑ i : Fin 4, delta i * y1 i 0 := by simp [ybar1, lam_eq_delta]
        linarith
      rw [hCs0, sub_zero]
      simp [yb, lam_eq_delta]
    have hsum1 : ∑ i : Fin 4, (C i 1 + delta i * y i 1 - Cstar i 1) = yb 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hC_clear 1, zero_add]
      have hCs1 : ∑ i : Fin 4, Cstar i 1 = 0 := by
        unfold Cstar
        rw [Finset.sum_add_distrib, C1_clearing 1, zero_add]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, delta_sum, one_mul]
        have : ybar1 1 = ∑ i : Fin 4, delta i * y1 i 1 := by simp [ybar1, lam_eq_delta]
        linarith
      rw [hCs1, sub_zero]
      simp [yb, lam_eq_delta]
    have hdiff : yb 0 - yb 1 = -(Lconst - Real.log r) := by
      have : ∑ i : Fin 4,
          ((C i 0 + delta i * y i 0 - Cstar i 0) - (C i 1 + delta i * y i 1 - Cstar i 1)) =
          yb 0 - yb 1 := by
        rw [Finset.sum_sub_distrib, hsum0, hsum1]
      rw [← this, Fin.sum_univ_four, hphi0, hphi1, hphi2, hphi3]
      have hdsum := delta_sum
      rw [Fin.sum_univ_four] at hdsum
      calc
        -delta 0 * (Lconst - Real.log r) + -delta 1 * (Lconst - Real.log r) +
          -delta 2 * (Lconst - Real.log r) + -delta 3 * (Lconst - Real.log r)
            = -(delta 0 + delta 1 + delta 2 + delta 3) * (Lconst - Real.log r) := by ring
        _ = -(Lconst - Real.log r) := by rw [hdsum]; ring
    linarith
  -- Prop. 3.5 FOC for every (i, w)
  have hfoc : ∀ i w, C i w + delta i * y i w = z i + Cstar i w + delta i * yb w := by
    intro i w
    have hw0 : ∀ i, C i 0 + delta i * y i 0 = z i + Cstar i 0 + delta i * yb 0 := fun i => by
      dsimp [z]; ring
    have hw1 : ∀ i,
        (C i 0 + delta i * y i 0 - Cstar i 0) - (C i 1 + delta i * y i 1 - Cstar i 1) =
        -delta i * (yb 1 - yb 0) →
        C i 1 + delta i * y i 1 = z i + Cstar i 1 + delta i * yb 1 := by
      intro i hi; dsimp [z]; linarith
    have hw2 : ∀ i,
        (C i 1 + delta i * y i 1 - Cstar i 1) = (C i 2 + delta i * y i 2 - Cstar i 2) →
        C i 1 + delta i * y i 1 = z i + Cstar i 1 + delta i * yb 1 →
        C i 2 + delta i * y i 2 = z i + Cstar i 2 + delta i * yb 2 := by
      intro i hi h1; rw [← hyb_symm]; linarith
    have h01_0 : C 0 1 + delta 0 * y 0 1 = z 0 + Cstar 0 1 + delta 0 * yb 1 := by
      apply hw1 0; rw [hd_eq]; unfold fAgent K0 at hf0; dsimp [C, y]
      have harg0 : 1 + -2 * r * u0 / deltaNeg 0 = 1 - 2 * r * u0 / deltaNeg 0 := by ring
      rw [harg0]; linarith
    have h01_2 : C 2 1 + delta 2 * y 2 1 = z 2 + Cstar 2 1 + delta 2 * yb 1 := by
      apply hw1 2; rw [hd_eq]; unfold fAgent K2 at hf2; dsimp [C, y]
      have harg2 : 1 + -2 * r * u2 / deltaNeg 2 = 1 - 2 * r * u2 / deltaNeg 2 := by ring
      rw [harg2]; linarith
    have h01_1 : C 1 1 + delta 1 * y 1 1 = z 1 + Cstar 1 1 + delta 1 * yb 1 := by
      apply hw1 1; rw [hd_eq]; unfold gVal K1 at hg; dsimp [C, y, c10, S1]; linarith
    have h12_1 : C 1 1 + delta 1 * y 1 1 - Cstar 1 1 = C 1 2 + delta 1 * y 1 2 - Cstar 1 2 := by
      unfold hAgent1 H1 at hh; dsimp [C, y, wv, S1]; linarith
    have h01_3 : C 3 1 + delta 3 * y 3 1 = z 3 + Cstar 3 1 + delta 3 * yb 1 := by
      apply hw1 3; rw [hd_eq]
      have hc30 : C 3 0 = C 1 0 := rfl
      have hc31 : C 3 1 = C 1 2 := rfl
      have hy30 : y 3 0 = y 1 0 := by simp [y, hc30, hdn13]
      have hy31 : y 3 1 = y 1 2 := by simp [y, hc31, hdn13]
      rw [hc30, hc31, hy30, hy31, ← Cstar_symm_13_0, ← Cstar_symm_13_2, ← hd13]
      unfold gVal K1 at hg; dsimp [C, y, c10, S1] at h12_1 ⊢; linarith
    fin_cases i <;> fin_cases w
    · exact hw0 0
    · exact h01_0
    · apply hw2 0 _ h01_0; dsimp [C, y]; rw [Cstar_symm_0]
    · exact hw0 1
    · exact h01_1
    · exact hw2 1 h12_1 h01_1
    · exact hw0 2
    · exact h01_2
    · apply hw2 2 _ h01_2; dsimp [C, y]; rw [Cstar_symm_2]
    · exact hw0 3
    · exact h01_3
    · apply hw2 3 _ h01_3
      have hc31 : C 3 1 = C 1 2 := rfl
      have hc32 : C 3 2 = C 1 1 := rfl
      have hy31 : y 3 1 = y 1 2 := by simp [y, hc31, hdn13]
      have hy32 : y 3 2 = y 1 1 := by simp [y, hc32, hdn13]
      rw [hc31, hc32, hy31, hy32, ← Cstar_symm_13_2, ← Cstar_symm_13_1, ← hd13]
      linarith
  -- Prop. 3.6 pricing measure identity: q w = Qstar w exp(-yb w) / Z
  have hQ_eq : ∀ w, q w = Qstar w * Real.exp (-yb w) / ∑ w' : Fin 3, Qstar w' * Real.exp (-yb w') := by
    have hratio : Qstar 1 * Real.exp (-yb 1) = r * (Qstar 0 * Real.exp (-yb 0)) := by
      have hQ10 : Qstar 1 / Qstar 0 = Real.exp Lconst := by
        unfold Qstar Lconst
        have hZ : ∑ w' : Fin 3, q1 w' * Real.exp (ybar1 w') ≠ 0 :=
          (Finset.sum_pos (fun w' _ => mul_pos (q1_pos w') (Real.exp_pos _))
            Finset.univ_nonempty).ne'
        rw [div_div_div_cancel_right₀ hZ]
        rw [Real.exp_add, Real.exp_log (div_pos (q1_pos 1) (q1_pos 0))]
        rw [Real.exp_sub]
        field_simp [(Real.exp_pos _).ne', (q1_pos 0).ne']
      have hQ1 : Qstar 1 = Qstar 0 * Real.exp Lconst := by
        rw [← hQ10, mul_div_cancel₀ _ (Qstar_pos 0).ne']
      rw [hQ1, mul_assoc, ← Real.exp_add]
      have hexp_eq : Lconst + -yb 1 = Real.log r + -yb 0 := by linarith
      rw [hexp_eq, Real.exp_add, Real.exp_log hr]
      ring
    have hratio2 : Qstar 2 * Real.exp (-yb 2) = r * (Qstar 0 * Real.exp (-yb 0)) := by
      rw [← Qstar_symm, ← hyb_symm]; exact hratio
    have hZ : ∑ w' : Fin 3, Qstar w' * Real.exp (-yb w') =
        (1 + 2 * r) * (Qstar 0 * Real.exp (-yb 0)) := by
      rw [Fin.sum_univ_three, hratio, hratio2]; ring
    have h0pos : Qstar 0 * Real.exp (-yb 0) ≠ 0 :=
      (mul_pos (Qstar_pos 0) (Real.exp_pos _)).ne'
    intro w
    rw [hZ]
    fin_cases w
    · dsimp [q]; field_simp [h12r.ne', h0pos, (Qstar_pos 0).ne']
    · dsimp [q]; rw [hratio]; field_simp [h12r.ne', h0pos, (Qstar_pos 0).ne']
    · dsimp [q]; rw [hratio2]; field_simp [h12r.ne', h0pos, (Qstar_pos 0).ne']
  -- Assemble IsNashEq z and z 0 formula
  refine ⟨z, ⟨hz_sum, C, q, hC_feas, hC_clear, hq_pos, hq_sum, hfoc, hQ_eq, hzero_mean⟩, ?_⟩
  dsimp [z, C, yb, y]
  simp only [Fin.sum_univ_four, lam_eq_delta, hd13, hdn13]
  have harg0 : 1 + -2 * r * u0 / deltaNeg 0 = 1 - 2 * r * u0 / deltaNeg 0 := by ring
  have harg2 : 1 + -2 * r * u2 / deltaNeg 2 = 1 - 2 * r * u2 / deltaNeg 2 := by ring
  rw [harg0, harg2]
  ring




/-! ## Part 7: Certified Brackets and Existence of `z^(2)` and `z^(3)` -/

set_option maxHeartbeats 2000000

/-- Variant of `exists_nashEq_on_bracket` accepting a general feasibility proof for `c10`
    and pointwise narrow-box sign proofs for `g(a) > 0` and `g(b) < 0`. -/
lemma exists_nashEq_on_bracket'
    {a b u0L u0H u2L u2H vL vH : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hu0LH : u0L < u0H) (hu2LH : u2L < u2H) (hvLH : vL < vH)
    (hu0_feas_lo : -deltaNeg 0 < u0L) (hu0_feas_hi : 2 * b * u0H < deltaNeg 0) (hu0H_neg : u0H < 0)
    (hu2_feas_lo : -deltaNeg 2 < u2L) (hu2_feas_hi : 2 * b * u2H < deltaNeg 2) (hu2H_neg : u2H < 0)
    (hv_feas_lo : -deltaNeg 1 < vL)
    (hw_feas_lo : -deltaNeg 1 < -(u0H + u2H) - vH)
    (hf0_lo : ∀ r ∈ Set.Icc a b, 0 < fAgent 0 K0 r u0L)
    (hf0_hi : ∀ r ∈ Set.Icc a b, fAgent 0 K0 r u0H < 0)
    (hf2_lo : ∀ r ∈ Set.Icc a b, 0 < fAgent 2 K2 r u2L)
    (hf2_hi : ∀ r ∈ Set.Icc a b, fAgent 2 K2 r u2H < 0)
    (hc10_feas_at : ∀ r ∈ Set.Icc a b, ∀ u0 u2,
      u0 ∈ Set.Ioo u0L u0H → u2 ∈ Set.Ioo u2L u2H →
      fAgent 0 K0 r u0 = 0 → fAgent 2 K2 r u2 = 0 →
      -deltaNeg 1 < -r * (-(u0 + u2)))
    (hh_lo : ∀ S1 ∈ Set.Icc (-(u0H + u2H)) (-(u0L + u2L)), hAgent1 S1 vL < 0)
    (hh_hi : ∀ S1 ∈ Set.Icc (-(u0H + u2H)) (-(u0L + u2L)), 0 < hAgent1 S1 vH)
    (hg_a : ∀ u0 u2 v,
      u0 ∈ Set.Icc u0L u0H → u2 ∈ Set.Icc u2L u2H → v ∈ Set.Icc vL vH →
      fAgent 0 K0 a u0 = 0 → fAgent 2 K2 a u2 = 0 → hAgent1 (-(u0 + u2)) v = 0 →
      0 < gVal a (-a * (-(u0 + u2))) v)
    (hg_b : ∀ u0 u2 v,
      u0 ∈ Set.Icc u0L u0H → u2 ∈ Set.Icc u2L u2H → v ∈ Set.Icc vL vH →
      fAgent 0 K0 b u0 = 0 → fAgent 2 K2 b u2 = 0 → hAgent1 (-(u0 + u2)) v = 0 →
      gVal b (-b * (-(u0 + u2))) v < 0) :
    ∃ r u0 u2 v : ℝ,
      r ∈ Set.Icc a b ∧
      u0 ∈ Set.Ioo u0L u0H ∧
      u2 ∈ Set.Ioo u2L u2H ∧
      v ∈ Set.Ioo vL vH ∧
      fAgent 0 K0 r u0 = 0 ∧
      fAgent 2 K2 r u2 = 0 ∧
      ∃ z : Fin 4 → ℝ,
        IsNashEq z ∧
        z 0 = -2 * r * u0 +
          delta 0 * (Real.log (1 - 2 * r * u0 / deltaNeg 0) -
            (delta 0 * Real.log (1 - 2 * r * u0 / deltaNeg 0) +
              2 * delta 1 * Real.log (1 + (-r * (-(u0 + u2))) / deltaNeg 1) +
              delta 2 * Real.log (1 - 2 * r * u2 / deltaNeg 2))) -
          Cstar 0 0 := by
  have hdn0 : 0 < deltaNeg 0 := deltaNeg_pos 0
  have hdn1 : 0 < deltaNeg 1 := deltaNeg_pos 1
  have hdn2 : 0 < deltaNeg 2 := deltaNeg_pos 2
  have hcont_f : ∀ i K uL uH, -deltaNeg i < uL → 2 * b * uH < deltaNeg i → uH < 0 →
      ContinuousOn (fun p : ℝ × ℝ => fAgent i K p.1 p.2) (Set.Icc a b ×ˢ Set.Icc uL uH) := by
    intro i K uL uH hL hH hneg
    have hdni : 0 < deltaNeg i := deltaNeg_pos i
    unfold fAgent
    refine ((((((continuousOn_const.mul continuousOn_fst).mul continuousOn_snd).add
      (continuousOn_const.mul (ContinuousOn.log ?_ ?_))).sub continuousOn_snd).sub
      (continuousOn_const.mul (ContinuousOn.log ?_ ?_))).sub
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub
        (ContinuousOn.log continuousOn_fst ?_)))))
    · exact continuousOn_const.sub
        (((continuousOn_const.mul continuousOn_fst).mul continuousOn_snd).div_const _)
    · intro p hp
      have : 2 * p.1 * p.2 < deltaNeg i := by
        linarith [mul_neg_of_pos_of_neg (by linarith [ha, hp.1.1] : 0 < 2 * p.1)
          (lt_of_le_of_lt hp.2.2 hneg), hdni]
      exact (by rw [sub_pos, div_lt_one hdni]; exact this : 0 < 1 - 2 * p.1 * p.2 / deltaNeg i).ne'
    · exact continuousOn_const.add (continuousOn_snd.div_const _)
    · intro p hp
      have : -deltaNeg i < p.2 := lt_of_lt_of_le hL hp.2.1
      exact (by
        have : -1 < p.2 / deltaNeg i := by rw [lt_div_iff₀ hdni]; linarith
        linarith : 0 < 1 + p.2 / deltaNeg i).ne'
    · intro p hp; exact (lt_of_lt_of_le ha hp.1.1).ne'
  obtain ⟨u0, hu0_cont, hu0_mem, hu0_zero⟩ := exists_continuous_root_antitone hu0LH
    (fAgent 0 K0)
    (hcont_f 0 K0 u0L u0H hu0_feas_lo hu0_feas_hi hu0H_neg)
    (fun r hr => fAgent_strictAntiOn 0 K0 (lt_of_lt_of_le ha hr.1) hu0_feas_lo
      (by linarith [mul_neg_of_pos_of_neg (by linarith [ha, hr.1] : 0 < 2 * r) hu0H_neg, hdn0]))
    hf0_lo hf0_hi
  obtain ⟨u2, hu2_cont, hu2_mem, hu2_zero⟩ := exists_continuous_root_antitone hu2LH
    (fAgent 2 K2)
    (hcont_f 2 K2 u2L u2H hu2_feas_lo hu2_feas_hi hu2H_neg)
    (fun r hr => fAgent_strictAntiOn 2 K2 (lt_of_lt_of_le ha hr.1) hu2_feas_lo
      (by linarith [mul_neg_of_pos_of_neg (by linarith [ha, hr.1] : 0 < 2 * r) hu2H_neg, hdn2]))
    hf2_lo hf2_hi
  let S1L : ℝ := -(u0H + u2H)
  let S1H : ℝ := -(u0L + u2L)
  have hcont_h : ContinuousOn (fun p : ℝ × ℝ => hAgent1 p.1 p.2) (Set.Icc S1L S1H ×ˢ Set.Icc vL vH) := by
    unfold hAgent1
    refine ((((continuousOn_snd.add (continuousOn_const.mul (ContinuousOn.log ?_ ?_))).sub
      (continuousOn_fst.sub continuousOn_snd)).sub
      (continuousOn_const.mul (ContinuousOn.log ?_ ?_))).sub continuousOn_const)
    · exact continuousOn_const.add (continuousOn_snd.div_const _)
    · intro p hp
      have : -deltaNeg 1 < p.2 := lt_of_lt_of_le hv_feas_lo hp.2.1
      exact (by
        have : -1 < p.2 / deltaNeg 1 := by rw [lt_div_iff₀ hdn1]; linarith
        linarith : 0 < 1 + p.2 / deltaNeg 1).ne'
    · exact continuousOn_const.add ((continuousOn_fst.sub continuousOn_snd).div_const _)
    · intro p hp
      have : -deltaNeg 1 < p.1 - p.2 := by linarith [hw_feas_lo, hp.1.1, hp.2.2]
      exact (by
        have : -1 < (p.1 - p.2) / deltaNeg 1 := by rw [lt_div_iff₀ hdn1]; linarith
        linarith : 0 < 1 + (p.1 - p.2) / deltaNeg 1).ne'
  obtain ⟨vFn, hv_cont, hv_mem, hv_zero⟩ := exists_continuous_root_mono hvLH
    hAgent1 hcont_h
    (fun S1 hS1 => hAgent1_strictMonoOn hv_feas_lo (by linarith [hw_feas_lo, hS1.1]))
    hh_lo hh_hi
  let S1Fn : ℝ → ℝ := fun r => -(u0 r + u2 r)
  let c10Fn : ℝ → ℝ := fun r => -r * S1Fn r
  let gFn : ℝ → ℝ := fun r => gVal r (c10Fn r) (vFn (S1Fn r))
  have hS1_maps : ∀ r ∈ Set.Icc a b, S1Fn r ∈ Set.Icc S1L S1H := by
    intro r hr
    have h0 := hu0_mem r hr
    have h2 := hu2_mem r hr
    exact ⟨by dsimp [S1Fn, S1L]; linarith [h0.2, h2.2],
           by dsimp [S1Fn, S1H]; linarith [h0.1, h2.1]⟩
  have hS1_cont : ContinuousOn S1Fn (Set.Icc a b) := (hu0_cont.add hu2_cont).neg
  have hc10_cont : ContinuousOn c10Fn (Set.Icc a b) := continuousOn_id.neg.mul hS1_cont
  have hv_comp_cont : ContinuousOn (fun r => vFn (S1Fn r)) (Set.Icc a b) :=
    hv_cont.comp hS1_cont hS1_maps
  have hg_cont : ContinuousOn gFn (Set.Icc a b) := by
    unfold gFn gVal
    refine (((((hc10_cont.add (continuousOn_const.mul (ContinuousOn.log ?_ ?_))).sub
      (hv_comp_cont.add (continuousOn_const.mul (ContinuousOn.log ?_ ?_)))).sub
      continuousOn_const).add
      (continuousOn_const.mul (continuousOn_const.sub (ContinuousOn.log continuousOn_id ?_)))))
    · exact continuousOn_const.add (hc10_cont.div_const _)
    · intro r hr
      have hc := hc10_feas_at r hr (u0 r) (u2 r) (hu0_mem r hr) (hu2_mem r hr)
        (hu0_zero r hr) (hu2_zero r hr)
      exact (by
        have : -1 < c10Fn r / deltaNeg 1 := by rw [lt_div_iff₀ hdn1]; linarith
        linarith : 0 < 1 + c10Fn r / deltaNeg 1).ne'
    · exact continuousOn_const.add (hv_comp_cont.div_const _)
    · intro r hr
      have hv := hv_mem (S1Fn r) (hS1_maps r hr)
      have : -deltaNeg 1 < vFn (S1Fn r) := lt_trans hv_feas_lo hv.1
      exact (by
        have : -1 < vFn (S1Fn r) / deltaNeg 1 := by rw [lt_div_iff₀ hdn1]; linarith
        linarith : 0 < 1 + vFn (S1Fn r) / deltaNeg 1).ne'
    · intro r hr; exact (lt_of_lt_of_le ha hr.1).ne'
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, le_of_lt hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨le_of_lt hab, le_rfl⟩
  have hga : 0 < gFn a := by
    have h0a := hu0_mem a ha_mem
    have h2a := hu2_mem a ha_mem
    have hva := hv_mem (S1Fn a) (hS1_maps a ha_mem)
    exact hg_a (u0 a) (u2 a) (vFn (S1Fn a))
      ⟨le_of_lt h0a.1, le_of_lt h0a.2⟩ ⟨le_of_lt h2a.1, le_of_lt h2a.2⟩
      ⟨le_of_lt hva.1, le_of_lt hva.2⟩
      (hu0_zero a ha_mem) (hu2_zero a ha_mem) (hv_zero (S1Fn a) (hS1_maps a ha_mem))
  have hgb : gFn b < 0 := by
    have h0b := hu0_mem b hb_mem
    have h2b := hu2_mem b hb_mem
    have hvb := hv_mem (S1Fn b) (hS1_maps b hb_mem)
    exact hg_b (u0 b) (u2 b) (vFn (S1Fn b))
      ⟨le_of_lt h0b.1, le_of_lt h0b.2⟩ ⟨le_of_lt h2b.1, le_of_lt h2b.2⟩
      ⟨le_of_lt hvb.1, le_of_lt hvb.2⟩
      (hu0_zero b hb_mem) (hu2_zero b hb_mem) (hv_zero (S1Fn b) (hS1_maps b hb_mem))
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' (le_of_lt hab) hg_cont
    ⟨le_of_lt hgb, le_of_lt hga⟩
  have h0m := hu0_mem r hr
  have h2m := hu2_mem r hr
  have hSm := hS1_maps r hr
  have hvm := hv_mem (S1Fn r) hSm
  have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
  have hc10_lo' : -deltaNeg 1 < -r * (-(u0 r + u2 r)) :=
    hc10_feas_at r hr (u0 r) (u2 r) h0m h2m (hu0_zero r hr) (hu2_zero r hr)
  obtain ⟨z, hNash, hz0⟩ := isNashEq_of_z2_root hr_pos
    (lt_trans hu0_feas_lo h0m.1) (by linarith [mul_neg_of_pos_of_neg (by linarith [hr_pos] : 0 < 2 * r) (lt_trans h0m.2 hu0H_neg), hdn0])
    (lt_trans hu2_feas_lo h2m.1) (by linarith [mul_neg_of_pos_of_neg (by linarith [hr_pos] : 0 < 2 * r) (lt_trans h2m.2 hu2H_neg), hdn2])
    hc10_lo' (lt_trans hv_feas_lo hvm.1) (by linarith [hw_feas_lo, hSm.1, hvm.2])
    (hu0_zero r hr) (hu2_zero r hr) (hv_zero (S1Fn r) hSm) hgr
  exact ⟨r, u0 r, u2 r, vFn (S1Fn r), hr, h0m, h2m, hvm, hu0_zero r hr, hu2_zero r hr, z, hNash, hz0⟩

lemma g_pos_at_a2 (u0 u2 v : ℝ)
    (hu0_in : u0 ∈ Set.Icc ((-19 : ℝ) / 25) ((-37 : ℝ) / 50))
    (hu2_in : u2 ∈ Set.Icc ((-299 : ℝ) / 10000) ((-297 : ℝ) / 10000))
    (hv_in  : v  ∈ Set.Icc ((-97 : ℝ) / 100) ((-19 : ℝ) / 20))
    (hf0 : fAgent 0 K0 ((21 : ℝ) / 25) u0 = 0)
    (hf2 : fAgent 2 K2 ((21 : ℝ) / 25) u2 = 0)
    (hh  : hAgent1 (-(u0 + u2)) v = 0) :
    0 < gVal ((21 : ℝ) / 25) (-((21 : ℝ) / 25) * (-(u0 + u2))) v := by
  have hf0L : 0 < fAgent 0 K0 ((21 : ℝ) / 25) ((-189 : ℝ) / 250) := by
    unfold fAgent
    have hl1 : (41272527 : ℝ) / 50000000 ≤ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-189 : ℝ) / 250) / deltaNeg 0) ∧ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-189 : ℝ) / 250) / deltaNeg 0) ≤ (2579533 : ℝ) / 3125000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((21 : ℝ) / 25) * ((-189 : ℝ) / 250) / deltaNeg 0) (y := (3139 : ℝ) / 2750) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (3139 : ℝ) / 2750) (lo := (26460673 : ℝ) / 200000000) (hi := (16537921 : ℝ) / 125000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-72119193 : ℝ) / 50000000 ≤ Real.log (1 + ((-189 : ℝ) / 250) / deltaNeg 0) ∧ Real.log (1 + ((-189 : ℝ) / 250) / deltaNeg 0) ≤ (-72119191 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-189 : ℝ) / 250) / deltaNeg 0) (y := (104 : ℝ) / 55) (-3) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (104 : ℝ) / 55) (lo := (39816107 : ℝ) / 62500000) (hi := (127411543 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (-871767 : ℝ) / 5000000 ≤ Real.log ((21 : ℝ) / 25) ∧ Real.log ((21 : ℝ) / 25) ≤ (-8717669 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (21 : ℝ) / 25) (y := (42 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (42 : ℝ) / 25) (lo := (8106153 : ℝ) / 15625000) (hi := (103758759 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf0H : fAgent 0 K0 ((21 : ℝ) / 25) ((-75599 : ℝ) / 100000) < 0 := by
    unfold fAgent
    have hl1 : (82544311 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-75599 : ℝ) / 100000) / deltaNeg 0) ∧ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-75599 : ℝ) / 100000) / deltaNeg 0) ≤ (82544313 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((21 : ℝ) / 25) * ((-75599 : ℝ) / 100000) / deltaNeg 0) (y := (941693 : ℝ) / 825000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (941693 : ℝ) / 825000) (lo := (132295931 : ℝ) / 1000000000) (hi := (66147967 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-144234113 : ℝ) / 100000000 ≤ Real.log (1 + ((-75599 : ℝ) / 100000) / deltaNeg 0) ∧ Real.log (1 + ((-75599 : ℝ) / 100000) / deltaNeg 0) ≤ (-144234109 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-75599 : ℝ) / 100000) / deltaNeg 0) (y := (23401 : ℝ) / 12375) (-3) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (23401 : ℝ) / 12375) (lo := (637100447 : ℝ) / 1000000000) (hi := (12742009 : ℝ) / 20000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (-871767 : ℝ) / 5000000 ≤ Real.log ((21 : ℝ) / 25) ∧ Real.log ((21 : ℝ) / 25) ≤ (-8717669 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (21 : ℝ) / 25) (y := (42 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (42 : ℝ) / 25) (lo := (8106153 : ℝ) / 15625000) (hi := (103758759 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf2L : 0 < fAgent 2 K2 ((21 : ℝ) / 25) ((-1491 : ℝ) / 50000) := by
    unfold fAgent
    have hl1 : (1964097 : ℝ) / 2000000 ≤ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-1491 : ℝ) / 50000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-1491 : ℝ) / 50000) / deltaNeg 2) ≤ (24551213 : ℝ) / 25000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((21 : ℝ) / 25) * ((-1491 : ℝ) / 50000) / deltaNeg 2) (y := (16687 : ℝ) / 12500) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (16687 : ℝ) / 12500) (lo := (288901327 : ℝ) / 1000000000) (hi := (28890133 : ℝ) / 100000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-511599589 : ℝ) / 100000000 ≤ Real.log (1 + ((-1491 : ℝ) / 50000) / deltaNeg 2) ∧ Real.log (1 + ((-1491 : ℝ) / 50000) / deltaNeg 2) ≤ (-25579979 : ℝ) / 5000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-1491 : ℝ) / 50000) / deltaNeg 2) (y := (192 : ℝ) / 125) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 6 (x := (192 : ℝ) / 125) (lo := (429181633 : ℝ) / 1000000000) (hi := (107295409 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (-871767 : ℝ) / 5000000 ≤ Real.log ((21 : ℝ) / 25) ∧ Real.log ((21 : ℝ) / 25) ≤ (-8717669 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (21 : ℝ) / 25) (y := (42 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (42 : ℝ) / 25) (lo := (8106153 : ℝ) / 15625000) (hi := (103758759 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf2H : fAgent 2 K2 ((21 : ℝ) / 25) ((-2981 : ℝ) / 100000) < 0 := by
    unfold fAgent
    have hl1 : (49091937 : ℝ) / 50000000 ≤ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-2981 : ℝ) / 100000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-2981 : ℝ) / 100000) / deltaNeg 2) ≤ (24545969 : ℝ) / 25000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((21 : ℝ) / 25) * ((-2981 : ℝ) / 100000) / deltaNeg 2) (y := (33367 : ℝ) / 25000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (33367 : ℝ) / 25000) (lo := (288691561 : ℝ) / 1000000000) (hi := (72172891 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-506192867 : ℝ) / 100000000 ≤ Real.log (1 + ((-2981 : ℝ) / 100000) / deltaNeg 2) ∧ Real.log (1 + ((-2981 : ℝ) / 100000) / deltaNeg 2) ≤ (-253096429 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-2981 : ℝ) / 100000) / deltaNeg 2) (y := (608 : ℝ) / 375) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (608 : ℝ) / 375) (lo := (241624427 : ℝ) / 500000000) (hi := (483248857 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (-871767 : ℝ) / 5000000 ≤ Real.log ((21 : ℝ) / 25) ∧ Real.log ((21 : ℝ) / 25) ≤ (-8717669 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (21 : ℝ) / 25) (y := (42 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (42 : ℝ) / 25) (lo := (8106153 : ℝ) / 15625000) (hi := (103758759 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hhL : hAgent1 ((3929 : ℝ) / 5000) ((-47957 : ℝ) / 50000) < 0 := by
    unfold hAgent1
    have hl1 : (-10838263 : ℝ) / 3125000 ≤ Real.log (1 + ((-47957 : ℝ) / 50000) / deltaNeg 1) ∧ Real.log (1 + ((-47957 : ℝ) / 50000) / deltaNeg 1) ≤ (-346824409 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-47957 : ℝ) / 50000) / deltaNeg 1) (y := (24688 : ℝ) / 12375) (-6) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (24688 : ℝ) / 12375) (lo := (345319493 : ℝ) / 500000000) (hi := (690638989 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (101615983 : ℝ) / 100000000 ≤ Real.log (1 + (((3929 : ℝ) / 5000) - ((-47957 : ℝ) / 50000)) / deltaNeg 1) ∧ Real.log (1 + (((3929 : ℝ) / 5000) - ((-47957 : ℝ) / 50000)) / deltaNeg 1) ≤ (20323197 : ℝ) / 20000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((3929 : ℝ) / 5000) - ((-47957 : ℝ) / 50000)) / deltaNeg 1) (y := (136747 : ℝ) / 99000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (136747 : ℝ) / 99000) (lo := (80753163 : ℝ) / 250000000) (hi := (64602531 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have hhH : 0 < hAgent1 ((39291 : ℝ) / 50000) ((-11989 : ℝ) / 12500) := by
    unfold hAgent1
    have hl1 : (-86689907 : ℝ) / 25000000 ≤ Real.log (1 + ((-11989 : ℝ) / 12500) / deltaNeg 1) ∧ Real.log (1 + ((-11989 : ℝ) / 12500) / deltaNeg 1) ≤ (-346759621 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-11989 : ℝ) / 12500) / deltaNeg 1) (y := (24704 : ℝ) / 12375) (-6) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (24704 : ℝ) / 12375) (lo := (43205429 : ℝ) / 62500000) (hi := (691286867 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (101615983 : ℝ) / 100000000 ≤ Real.log (1 + (((39291 : ℝ) / 50000) - ((-11989 : ℝ) / 12500)) / deltaNeg 1) ∧ Real.log (1 + (((39291 : ℝ) / 50000) - ((-11989 : ℝ) / 12500)) / deltaNeg 1) ≤ (20323197 : ℝ) / 20000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((39291 : ℝ) / 50000) - ((-11989 : ℝ) / 12500)) / deltaNeg 1) (y := (136747 : ℝ) / 99000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (136747 : ℝ) / 99000) (lo := (80753163 : ℝ) / 250000000) (hi := (64602531 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have hg_box : ∀ c10 v, (-825111 : ℝ) / 1250000 ≤ c10 → c10 ≤ (-82509 : ℝ) / 125000 → (-47957 : ℝ) / 50000 ≤ v → v ≤ (-11989 : ℝ) / 12500 → 0 < gVal ((21 : ℝ) / 25) c10 v := by
    intro c10 v hcL hcH hvL hvH
    unfold gVal
    have hlc : (-6868009 : ℝ) / 6250000 ≤ Real.log (1 + ((-825111 : ℝ) / 1250000) / deltaNeg 1) ∧ Real.log (1 + ((-825111 : ℝ) / 1250000) / deltaNeg 1) ≤ (-109888141 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-825111 : ℝ) / 1250000) / deltaNeg 1) (y := (45821 : ℝ) / 34375) (-2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (45821 : ℝ) / 34375) (lo := (17963309 : ℝ) / 62500000) (hi := (287412947 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlv : (-86689907 : ℝ) / 25000000 ≤ Real.log (1 + ((-11989 : ℝ) / 12500) / deltaNeg 1) ∧ Real.log (1 + ((-11989 : ℝ) / 12500) / deltaNeg 1) ≤ (-346759621 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-11989 : ℝ) / 12500) / deltaNeg 1) (y := (24704 : ℝ) / 12375) (-6) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (24704 : ℝ) / 12375) (lo := (43205429 : ℝ) / 62500000) (hi := (691286867 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (-871767 : ℝ) / 5000000 ≤ Real.log ((21 : ℝ) / 25) ∧ Real.log ((21 : ℝ) / 25) ≤ (-8717669 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (21 : ℝ) / 25) (y := (42 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (42 : ℝ) / 25) (lo := (8106153 : ℝ) / 15625000) (hi := (103758759 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK1 := K1_bounds
    have hL := Lconst_bounds
    have hlmc : Real.log (1 + ((-825111 : ℝ) / 1250000) / deltaNeg 1) ≤ Real.log (1 + c10 / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) (by have := div_le_div_of_nonneg_right hcL (deltaNeg_pos 1).le; linarith)
    have hlmv : Real.log (1 + v / deltaNeg 1) ≤ Real.log (1 + ((-11989 : ℝ) / 12500) / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith) (by have := div_le_div_of_nonneg_right hvH (deltaNeg_pos 1).le; linarith)
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have ha0 : StrictAntiOn (fAgent 0 K0 ((21 : ℝ) / 25)) (Set.Icc ((-19 : ℝ) / 25) ((-37 : ℝ) / 50)) :=
    fAgent_strictAntiOn 0 K0 (by norm_num) (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta])
  have ha2 : StrictAntiOn (fAgent 2 K2 ((21 : ℝ) / 25)) (Set.Icc ((-299 : ℝ) / 10000) ((-297 : ℝ) / 10000)) :=
    fAgent_strictAntiOn 2 K2 (by norm_num) (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta])
  have hu0L : (-189 : ℝ) / 250 ≤ u0 := by
    by_contra hlt; push Not at hlt
    have := ha0.antitoneOn hu0_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt); linarith
  have hu0H : u0 ≤ (-75599 : ℝ) / 100000 := by
    by_contra hlt; push Not at hlt
    have := ha0.antitoneOn ⟨by norm_num, by norm_num⟩ hu0_in (le_of_lt hlt); linarith
  have hu2L : (-1491 : ℝ) / 50000 ≤ u2 := by
    by_contra hlt; push Not at hlt
    have := ha2.antitoneOn hu2_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt); linarith
  have hu2H : u2 ≤ (-2981 : ℝ) / 100000 := by
    by_contra hlt; push Not at hlt
    have := ha2.antitoneOn ⟨by norm_num, by norm_num⟩ hu2_in (le_of_lt hlt); linarith
  have hSL : (3929 : ℝ) / 5000 ≤ -(u0 + u2) := by linarith
  have hSH : -(u0 + u2) ≤ (39291 : ℝ) / 50000 := by linarith
  have hhm : StrictMonoOn (hAgent1 (-(u0 + u2))) (Set.Icc ((-97 : ℝ) / 100) ((-19 : ℝ) / 20)) :=
    hAgent1_strictMonoOn (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta]; linarith)
  have hvL_le : (-47957 : ℝ) / 50000 ≤ v := by
    by_contra hlt; push Not at hlt
    have h1 := hhm.monotoneOn hv_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt)
    have h2 : hAgent1 (-(u0 + u2)) ((-47957 : ℝ) / 50000) ≤ hAgent1 ((3929 : ℝ) / 5000) ((-47957 : ℝ) / 50000) := by
      unfold hAgent1
      have hw_arg : 1 + (((3929 : ℝ) / 5000) - ((-47957 : ℝ) / 50000)) / deltaNeg 1 ≤ 1 + (-(u0 + u2) - ((-47957 : ℝ) / 50000)) / deltaNeg 1 := by
        have := div_le_div_of_nonneg_right (by linarith : ((3929 : ℝ) / 5000) - ((-47957 : ℝ) / 50000) ≤ -(u0 + u2) - ((-47957 : ℝ) / 50000)) (deltaNeg_pos 1).le
        linarith
      have hw := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) hw_arg
      have hd1_pos : 0 < delta 1 := delta_pos 1
      nlinarith
    linarith
  have hvH_le : v ≤ (-11989 : ℝ) / 12500 := by
    by_contra hlt; push Not at hlt
    have h1 := hhm.monotoneOn ⟨by norm_num, by norm_num⟩ hv_in (le_of_lt hlt)
    have h2 : hAgent1 ((39291 : ℝ) / 50000) ((-11989 : ℝ) / 12500) ≤ hAgent1 (-(u0 + u2)) ((-11989 : ℝ) / 12500) := by
      unfold hAgent1
      have hw_arg : 1 + (-(u0 + u2) - ((-11989 : ℝ) / 12500)) / deltaNeg 1 ≤ 1 + (((39291 : ℝ) / 50000) - ((-11989 : ℝ) / 12500)) / deltaNeg 1 := by
        have := div_le_div_of_nonneg_right (by linarith : -(u0 + u2) - ((-11989 : ℝ) / 12500) ≤ ((39291 : ℝ) / 50000) - ((-11989 : ℝ) / 12500)) (deltaNeg_pos 1).le
        linarith
      have hw := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith) hw_arg
      have hd1_pos : 0 < delta 1 := delta_pos 1
      nlinarith
    linarith
  exact hg_box _ _ (by linarith) (by linarith) hvL_le hvH_le

lemma g_neg_at_b2 (u0 u2 v : ℝ)
    (hu0_in : u0 ∈ Set.Icc ((-19 : ℝ) / 25) ((-37 : ℝ) / 50))
    (hu2_in : u2 ∈ Set.Icc ((-299 : ℝ) / 10000) ((-297 : ℝ) / 10000))
    (hv_in  : v  ∈ Set.Icc ((-97 : ℝ) / 100) ((-19 : ℝ) / 20))
    (hf0 : fAgent 0 K0 ((43 : ℝ) / 50) u0 = 0)
    (hf2 : fAgent 2 K2 ((43 : ℝ) / 50) u2 = 0)
    (hh  : hAgent1 (-(u0 + u2)) v = 0) :
    gVal ((43 : ℝ) / 50) (-((43 : ℝ) / 50) * (-(u0 + u2))) v < 0 := by
  have hf0L : 0 < fAgent 0 K0 ((43 : ℝ) / 50) ((-4657 : ℝ) / 6250) := by
    unfold fAgent
    have hl1 : (41526879 : ℝ) / 50000000 ≤ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-4657 : ℝ) / 6250) / deltaNeg 0) ∧ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-4657 : ℝ) / 6250) / deltaNeg 0) ≤ (259543 : ℝ) / 312500 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((43 : ℝ) / 50) * ((-4657 : ℝ) / 6250) / deltaNeg 0) (y := (709877 : ℝ) / 618750) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (709877 : ℝ) / 618750) (lo := (85869 : ℝ) / 625000) (hi := (137390403 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-34923417 : ℝ) / 25000000 ≤ Real.log (1 + ((-4657 : ℝ) / 6250) / deltaNeg 0) ∧ Real.log (1 + ((-4657 : ℝ) / 6250) / deltaNeg 0) ≤ (-4365427 : ℝ) / 3125000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-4657 : ℝ) / 6250) / deltaNeg 0) (y := (24488 : ℝ) / 12375) (-3) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (24488 : ℝ) / 12375) (lo := (170626223 : ℝ) / 250000000) (hi := (136500979 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (-15082291 : ℝ) / 100000000 ≤ Real.log ((43 : ℝ) / 50) ∧ Real.log ((43 : ℝ) / 50) ≤ (-942643 : ℝ) / 6250000 := by
      have hfac := log_eq_zpow_two_mul (x := (43 : ℝ) / 50) (y := (43 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (43 : ℝ) / 25) (lo := (542324289 : ℝ) / 1000000000) (hi := (135581073 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf0H : fAgent 0 K0 ((43 : ℝ) / 50) ((-74511 : ℝ) / 100000) < 0 := by
    unfold fAgent
    have hl1 : (83053 : ℝ) / 100000 ≤ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-74511 : ℝ) / 100000) / deltaNeg 0) ∧ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-74511 : ℝ) / 100000) / deltaNeg 0) ≤ (83053003 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((43 : ℝ) / 50) * ((-74511 : ℝ) / 100000) / deltaNeg 0) (y := (630997 : ℝ) / 550000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (630997 : ℝ) / 550000) (lo := (34345707 : ℝ) / 250000000) (hi := (137382831 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-27937917 : ℝ) / 20000000 ≤ Real.log (1 + ((-74511 : ℝ) / 100000) / deltaNeg 0) ∧ Real.log (1 + ((-74511 : ℝ) / 100000) / deltaNeg 0) ≤ (-139689581 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-74511 : ℝ) / 100000) / deltaNeg 0) (y := (2721 : ℝ) / 1375) (-3) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (2721 : ℝ) / 1375) (lo := (682545727 : ℝ) / 1000000000) (hi := (68254573 : ℝ) / 100000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (-15082291 : ℝ) / 100000000 ≤ Real.log ((43 : ℝ) / 50) ∧ Real.log ((43 : ℝ) / 50) ≤ (-942643 : ℝ) / 6250000 := by
      have hfac := log_eq_zpow_two_mul (x := (43 : ℝ) / 50) (y := (43 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (43 : ℝ) / 25) (lo := (542324289 : ℝ) / 1000000000) (hi := (135581073 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf2L : 0 < fAgent 2 K2 ((43 : ℝ) / 50) ((-1491 : ℝ) / 50000) := by
    unfold fAgent
    have hl1 : (49841527 : ℝ) / 50000000 ≤ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-1491 : ℝ) / 50000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-1491 : ℝ) / 50000) / deltaNeg 2) ≤ (6230191 : ℝ) / 6250000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((43 : ℝ) / 50) * ((-1491 : ℝ) / 50000) / deltaNeg 2) (y := (33871 : ℝ) / 25000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (33871 : ℝ) / 25000) (lo := (60736673 : ℝ) / 200000000) (hi := (37960421 : ℝ) / 125000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-511599589 : ℝ) / 100000000 ≤ Real.log (1 + ((-1491 : ℝ) / 50000) / deltaNeg 2) ∧ Real.log (1 + ((-1491 : ℝ) / 50000) / deltaNeg 2) ≤ (-25579979 : ℝ) / 5000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-1491 : ℝ) / 50000) / deltaNeg 2) (y := (192 : ℝ) / 125) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 6 (x := (192 : ℝ) / 125) (lo := (429181633 : ℝ) / 1000000000) (hi := (107295409 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (-15082291 : ℝ) / 100000000 ≤ Real.log ((43 : ℝ) / 50) ∧ Real.log ((43 : ℝ) / 50) ≤ (-942643 : ℝ) / 6250000 := by
      have hfac := log_eq_zpow_two_mul (x := (43 : ℝ) / 50) (y := (43 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (43 : ℝ) / 25) (lo := (542324289 : ℝ) / 1000000000) (hi := (135581073 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf2H : fAgent 2 K2 ((43 : ℝ) / 50) ((-2981 : ℝ) / 100000) < 0 := by
    unfold fAgent
    have hl1 : (99661893 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-2981 : ℝ) / 100000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-2981 : ℝ) / 100000) / deltaNeg 2) ≤ (19932379 : ℝ) / 20000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((43 : ℝ) / 50) * ((-2981 : ℝ) / 100000) / deltaNeg 2) (y := (203183 : ℝ) / 150000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (203183 : ℝ) / 150000) (lo := (60694351 : ℝ) / 200000000) (hi := (151735879 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-506192867 : ℝ) / 100000000 ≤ Real.log (1 + ((-2981 : ℝ) / 100000) / deltaNeg 2) ∧ Real.log (1 + ((-2981 : ℝ) / 100000) / deltaNeg 2) ≤ (-253096429 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-2981 : ℝ) / 100000) / deltaNeg 2) (y := (608 : ℝ) / 375) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (608 : ℝ) / 375) (lo := (241624427 : ℝ) / 500000000) (hi := (483248857 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (-15082291 : ℝ) / 100000000 ≤ Real.log ((43 : ℝ) / 50) ∧ Real.log ((43 : ℝ) / 50) ≤ (-942643 : ℝ) / 6250000 := by
      have hfac := log_eq_zpow_two_mul (x := (43 : ℝ) / 50) (y := (43 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (43 : ℝ) / 25) (lo := (542324289 : ℝ) / 1000000000) (hi := (135581073 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hhL : hAgent1 ((19373 : ℝ) / 25000) ((-48189 : ℝ) / 50000) < 0 := by
    unfold hAgent1
    have hl1 : (-363118253 : ℝ) / 100000000 ≤ Real.log (1 + ((-48189 : ℝ) / 50000) / deltaNeg 1) ∧ Real.log (1 + ((-48189 : ℝ) / 50000) / deltaNeg 1) ≤ (-181559123 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-48189 : ℝ) / 50000) / deltaNeg 1) (y := (6992 : ℝ) / 4125) (-6) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (6992 : ℝ) / 4125) (lo := (527700617 : ℝ) / 1000000000) (hi := (26385031 : ℝ) / 50000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (101387563 : ℝ) / 100000000 ≤ Real.log (1 + (((19373 : ℝ) / 25000) - ((-48189 : ℝ) / 50000)) / deltaNeg 1) ∧ Real.log (1 + (((19373 : ℝ) / 25000) - ((-48189 : ℝ) / 50000)) / deltaNeg 1) ≤ (50693783 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((19373 : ℝ) / 25000) - ((-48189 : ℝ) / 50000)) / deltaNeg 1) (y := (27287 : ℝ) / 19800) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (27287 : ℝ) / 19800) (lo := (320728459 : ℝ) / 1000000000) (hi := (160364231 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have hhH : 0 < hAgent1 ((38747 : ℝ) / 50000) ((-12047 : ℝ) / 12500) := by
    unfold hAgent1
    have hl1 : (-90760501 : ℝ) / 25000000 ≤ Real.log (1 + ((-12047 : ℝ) / 12500) / deltaNeg 1) ∧ Real.log (1 + ((-12047 : ℝ) / 12500) / deltaNeg 1) ≤ (-363041997 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-12047 : ℝ) / 12500) / deltaNeg 1) (y := (20992 : ℝ) / 12375) (-6) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (20992 : ℝ) / 12375) (lo := (528463103 : ℝ) / 1000000000) (hi := (264231553 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (101387563 : ℝ) / 100000000 ≤ Real.log (1 + (((38747 : ℝ) / 50000) - ((-12047 : ℝ) / 12500)) / deltaNeg 1) ∧ Real.log (1 + (((38747 : ℝ) / 50000) - ((-12047 : ℝ) / 12500)) / deltaNeg 1) ≤ (50693783 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((38747 : ℝ) / 50000) - ((-12047 : ℝ) / 12500)) / deltaNeg 1) (y := (27287 : ℝ) / 19800) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (27287 : ℝ) / 19800) (lo := (320728459 : ℝ) / 1000000000) (hi := (160364231 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have hg_box : ∀ c10 v, (-1666121 : ℝ) / 2500000 ≤ c10 → c10 ≤ (-833039 : ℝ) / 1250000 → (-48189 : ℝ) / 50000 ≤ v → v ≤ (-12047 : ℝ) / 12500 → gVal ((43 : ℝ) / 50) c10 v < 0 := by
    intro c10 v hcL hcH hvL hvH
    unfold gVal
    have hlc : (-2795733 : ℝ) / 2500000 ≤ Real.log (1 + ((-833039 : ℝ) / 1250000) / deltaNeg 1) ∧ Real.log (1 + ((-833039 : ℝ) / 1250000) / deltaNeg 1) ≤ (-111829317 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-833039 : ℝ) / 1250000) / deltaNeg 1) (y := (404461 : ℝ) / 309375) (-2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (404461 : ℝ) / 309375) (lo := (134000591 : ℝ) / 500000000) (hi := (53600237 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlv : (-363118253 : ℝ) / 100000000 ≤ Real.log (1 + ((-48189 : ℝ) / 50000) / deltaNeg 1) ∧ Real.log (1 + ((-48189 : ℝ) / 50000) / deltaNeg 1) ≤ (-181559123 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-48189 : ℝ) / 50000) / deltaNeg 1) (y := (6992 : ℝ) / 4125) (-6) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (6992 : ℝ) / 4125) (lo := (527700617 : ℝ) / 1000000000) (hi := (26385031 : ℝ) / 50000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (-15082291 : ℝ) / 100000000 ≤ Real.log ((43 : ℝ) / 50) ∧ Real.log ((43 : ℝ) / 50) ≤ (-942643 : ℝ) / 6250000 := by
      have hfac := log_eq_zpow_two_mul (x := (43 : ℝ) / 50) (y := (43 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (43 : ℝ) / 25) (lo := (542324289 : ℝ) / 1000000000) (hi := (135581073 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK1 := K1_bounds
    have hL := Lconst_bounds
    have hlmc : Real.log (1 + c10 / deltaNeg 1) ≤ Real.log (1 + ((-833039 : ℝ) / 1250000) / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith) (by have := div_le_div_of_nonneg_right hcH (deltaNeg_pos 1).le; linarith)
    have hlmv : Real.log (1 + ((-48189 : ℝ) / 50000) / deltaNeg 1) ≤ Real.log (1 + v / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) (by have := div_le_div_of_nonneg_right hvL (deltaNeg_pos 1).le; linarith)
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have ha0 : StrictAntiOn (fAgent 0 K0 ((43 : ℝ) / 50)) (Set.Icc ((-19 : ℝ) / 25) ((-37 : ℝ) / 50)) :=
    fAgent_strictAntiOn 0 K0 (by norm_num) (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta])
  have ha2 : StrictAntiOn (fAgent 2 K2 ((43 : ℝ) / 50)) (Set.Icc ((-299 : ℝ) / 10000) ((-297 : ℝ) / 10000)) :=
    fAgent_strictAntiOn 2 K2 (by norm_num) (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta])
  have hu0L : (-4657 : ℝ) / 6250 ≤ u0 := by
    by_contra hlt; push Not at hlt
    have := ha0.antitoneOn hu0_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt); linarith
  have hu0H : u0 ≤ (-74511 : ℝ) / 100000 := by
    by_contra hlt; push Not at hlt
    have := ha0.antitoneOn ⟨by norm_num, by norm_num⟩ hu0_in (le_of_lt hlt); linarith
  have hu2L : (-1491 : ℝ) / 50000 ≤ u2 := by
    by_contra hlt; push Not at hlt
    have := ha2.antitoneOn hu2_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt); linarith
  have hu2H : u2 ≤ (-2981 : ℝ) / 100000 := by
    by_contra hlt; push Not at hlt
    have := ha2.antitoneOn ⟨by norm_num, by norm_num⟩ hu2_in (le_of_lt hlt); linarith
  have hSL : (19373 : ℝ) / 25000 ≤ -(u0 + u2) := by linarith
  have hSH : -(u0 + u2) ≤ (38747 : ℝ) / 50000 := by linarith
  have hhm : StrictMonoOn (hAgent1 (-(u0 + u2))) (Set.Icc ((-97 : ℝ) / 100) ((-19 : ℝ) / 20)) :=
    hAgent1_strictMonoOn (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta]; linarith)
  have hvL_le : (-48189 : ℝ) / 50000 ≤ v := by
    by_contra hlt; push Not at hlt
    have h1 := hhm.monotoneOn hv_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt)
    have h2 : hAgent1 (-(u0 + u2)) ((-48189 : ℝ) / 50000) ≤ hAgent1 ((19373 : ℝ) / 25000) ((-48189 : ℝ) / 50000) := by
      unfold hAgent1
      have hw_arg : 1 + (((19373 : ℝ) / 25000) - ((-48189 : ℝ) / 50000)) / deltaNeg 1 ≤ 1 + (-(u0 + u2) - ((-48189 : ℝ) / 50000)) / deltaNeg 1 := by
        have := div_le_div_of_nonneg_right (by linarith : ((19373 : ℝ) / 25000) - ((-48189 : ℝ) / 50000) ≤ -(u0 + u2) - ((-48189 : ℝ) / 50000)) (deltaNeg_pos 1).le
        linarith
      have hw := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) hw_arg
      have hd1_pos : 0 < delta 1 := delta_pos 1
      nlinarith
    linarith
  have hvH_le : v ≤ (-12047 : ℝ) / 12500 := by
    by_contra hlt; push Not at hlt
    have h1 := hhm.monotoneOn ⟨by norm_num, by norm_num⟩ hv_in (le_of_lt hlt)
    have h2 : hAgent1 ((38747 : ℝ) / 50000) ((-12047 : ℝ) / 12500) ≤ hAgent1 (-(u0 + u2)) ((-12047 : ℝ) / 12500) := by
      unfold hAgent1
      have hw_arg : 1 + (-(u0 + u2) - ((-12047 : ℝ) / 12500)) / deltaNeg 1 ≤ 1 + (((38747 : ℝ) / 50000) - ((-12047 : ℝ) / 12500)) / deltaNeg 1 := by
        have := div_le_div_of_nonneg_right (by linarith : -(u0 + u2) - ((-12047 : ℝ) / 12500) ≤ ((38747 : ℝ) / 50000) - ((-12047 : ℝ) / 12500)) (deltaNeg_pos 1).le
        linarith
      have hw := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith) hw_arg
      have hd1_pos : 0 < delta 1 := delta_pos 1
      nlinarith
    linarith
  exact hg_box _ _ (by linarith) (by linarith) hvL_le hvH_le

theorem exists_nashEq_z2 : ∃ z2 : Fin 4 → ℝ, IsNashEq z2 ∧ z2 0 < 0 := by
  have hf0L : ∀ r ∈ Set.Icc ((21 : ℝ) / 25) ((43 : ℝ) / 50), 0 < fAgent 0 K0 r ((-19 : ℝ) / 25) := by
    intro r hr
    unfold fAgent
    have hl1 : (82841947 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-19 : ℝ) / 25) / deltaNeg 0) ∧ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-19 : ℝ) / 25) / deltaNeg 0) ≤ (1656839 : ℝ) / 2000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((21 : ℝ) / 25) * ((-19 : ℝ) / 25) / deltaNeg 0) (y := (1889 : ℝ) / 1650) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (1889 : ℝ) / 1650) (lo := (135272299 : ℝ) / 1000000000) (hi := (67636151 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-145962567 : ℝ) / 100000000 ≤ Real.log (1 + ((-19 : ℝ) / 25) / deltaNeg 0) ∧ Real.log (1 + ((-19 : ℝ) / 25) / deltaNeg 0) ≤ (-145962563 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-19 : ℝ) / 25) / deltaNeg 0) (y := (184 : ℝ) / 99) (-3) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (184 : ℝ) / 99) (lo := (309907953 : ℝ) / 500000000) (hi := (619815909 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlo : (-15082291 : ℝ) / 100000000 ≤ Real.log ((43 : ℝ) / 50) ∧ Real.log ((43 : ℝ) / 50) ≤ (-942643 : ℝ) / 6250000 := by
      have hfac := log_eq_zpow_two_mul (x := (43 : ℝ) / 50) (y := (43 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (43 : ℝ) / 25) (lo := (542324289 : ℝ) / 1000000000) (hi := (135581073 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hlogr : Real.log r ≤ Real.log ((43 : ℝ) / 50) := Real.log_le_log (by linarith [hr.1]) hr.2
    have h1le : 1 - 2 * ((21 : ℝ) / 25) * ((-19 : ℝ) / 25) / deltaNeg 0 ≤ 1 - 2 * r * ((-19 : ℝ) / 25) / deltaNeg 0 := by norm_num [deltaNeg_eq, delta]; nlinarith [hr.1]
    have hl1m : Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-19 : ℝ) / 25) / deltaNeg 0) ≤ Real.log (1 - 2 * r * ((-19 : ℝ) / 25) / deltaNeg 0) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) h1le
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    nlinarith [hr.1]
  have hf0H : ∀ r ∈ Set.Icc ((21 : ℝ) / 25) ((43 : ℝ) / 50), fAgent 0 K0 r ((-37 : ℝ) / 50) < 0 := by
    intro r hr
    unfold fAgent
    have hl1 : (82665331 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-37 : ℝ) / 50) / deltaNeg 0) ∧ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-37 : ℝ) / 50) / deltaNeg 0) ≤ (41332667 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((43 : ℝ) / 50) * ((-37 : ℝ) / 50) / deltaNeg 0) (y := (5657 : ℝ) / 4950) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (5657 : ℝ) / 4950) (lo := (66753069 : ℝ) / 500000000) (hi := (133506141 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-27524881 : ℝ) / 20000000 ≤ Real.log (1 + ((-37 : ℝ) / 50) / deltaNeg 0) ∧ Real.log (1 + ((-37 : ℝ) / 50) / deltaNeg 0) ≤ (-68812201 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-37 : ℝ) / 50) / deltaNeg 0) (y := (100 : ℝ) / 99) (-2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 2 (x := (100 : ℝ) / 99) (lo := (5025167 : ℝ) / 500000000) (hi := (10050337 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlo : (-871767 : ℝ) / 5000000 ≤ Real.log ((21 : ℝ) / 25) ∧ Real.log ((21 : ℝ) / 25) ≤ (-8717669 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (21 : ℝ) / 25) (y := (42 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (42 : ℝ) / 25) (lo := (8106153 : ℝ) / 15625000) (hi := (103758759 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hlogr : Real.log ((21 : ℝ) / 25) ≤ Real.log r := Real.log_le_log (by norm_num) hr.1
    have h1le : 1 - 2 * r * ((-37 : ℝ) / 50) / deltaNeg 0 ≤ 1 - 2 * ((43 : ℝ) / 50) * ((-37 : ℝ) / 50) / deltaNeg 0 := by norm_num [deltaNeg_eq, delta]; nlinarith [hr.2]
    have hl1m : Real.log (1 - 2 * r * ((-37 : ℝ) / 50) / deltaNeg 0) ≤ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-37 : ℝ) / 50) / deltaNeg 0) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; nlinarith [hr.1]) h1le
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    nlinarith [hr.2]
  have hf2L : ∀ r ∈ Set.Icc ((21 : ℝ) / 25) ((43 : ℝ) / 50), 0 < fAgent 2 K2 r ((-299 : ℝ) / 10000) := by
    intro r hr
    unfold fAgent
    have hl1 : (19674501 : ℝ) / 20000000 ≤ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-299 : ℝ) / 10000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-299 : ℝ) / 10000) / deltaNeg 2) ≤ (98372507 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((21 : ℝ) / 25) * ((-299 : ℝ) / 10000) / deltaNeg 2) (y := (3343 : ℝ) / 2500) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (3343 : ℝ) / 2500) (lo := (145288937 : ℝ) / 500000000) (hi := (290577877 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-570378257 : ℝ) / 100000000 ≤ Real.log (1 + ((-299 : ℝ) / 10000) / deltaNeg 2) ∧ Real.log (1 + ((-299 : ℝ) / 10000) / deltaNeg 2) ≤ (-285189123 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-299 : ℝ) / 10000) / deltaNeg 2) (y := (128 : ℝ) / 75) (-9) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (128 : ℝ) / 75) (lo := (534542149 : ℝ) / 1000000000) (hi := (66817769 : ℝ) / 125000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlo : (-15082291 : ℝ) / 100000000 ≤ Real.log ((43 : ℝ) / 50) ∧ Real.log ((43 : ℝ) / 50) ≤ (-942643 : ℝ) / 6250000 := by
      have hfac := log_eq_zpow_two_mul (x := (43 : ℝ) / 50) (y := (43 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (43 : ℝ) / 25) (lo := (542324289 : ℝ) / 1000000000) (hi := (135581073 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hlogr : Real.log r ≤ Real.log ((43 : ℝ) / 50) := Real.log_le_log (by linarith [hr.1]) hr.2
    have h1le : 1 - 2 * ((21 : ℝ) / 25) * ((-299 : ℝ) / 10000) / deltaNeg 2 ≤ 1 - 2 * r * ((-299 : ℝ) / 10000) / deltaNeg 2 := by norm_num [deltaNeg_eq, delta]; nlinarith [hr.1]
    have hl1m : Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-299 : ℝ) / 10000) / deltaNeg 2) ≤ Real.log (1 - 2 * r * ((-299 : ℝ) / 10000) / deltaNeg 2) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) h1le
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    nlinarith [hr.1]
  have hf2H : ∀ r ∈ Set.Icc ((21 : ℝ) / 25) ((43 : ℝ) / 50), fAgent 2 K2 r ((-297 : ℝ) / 10000) < 0 := by
    intro r hr
    unfold fAgent
    have hl1 : (99428827 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-297 : ℝ) / 10000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-297 : ℝ) / 10000) / deltaNeg 2) ≤ (99428829 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((43 : ℝ) / 50) * ((-297 : ℝ) / 10000) / deltaNeg 2) (y := (6757 : ℝ) / 5000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (6757 : ℝ) / 5000) (lo := (301141091 : ℝ) / 1000000000) (hi := (150570547 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-230258513 : ℝ) / 50000000 ≤ Real.log (1 + ((-297 : ℝ) / 10000) / deltaNeg 2) ∧ Real.log (1 + ((-297 : ℝ) / 10000) / deltaNeg 2) ≤ (-230258509 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-297 : ℝ) / 10000) / deltaNeg 2) (y := (32 : ℝ) / 25) (-7) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (32 : ℝ) / 25) (lo := (61715019 : ℝ) / 250000000) (hi := (246860079 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlo : (-871767 : ℝ) / 5000000 ≤ Real.log ((21 : ℝ) / 25) ∧ Real.log ((21 : ℝ) / 25) ≤ (-8717669 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (21 : ℝ) / 25) (y := (42 : ℝ) / 25) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (42 : ℝ) / 25) (lo := (8106153 : ℝ) / 15625000) (hi := (103758759 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hlogr : Real.log ((21 : ℝ) / 25) ≤ Real.log r := Real.log_le_log (by norm_num) hr.1
    have h1le : 1 - 2 * r * ((-297 : ℝ) / 10000) / deltaNeg 2 ≤ 1 - 2 * ((43 : ℝ) / 50) * ((-297 : ℝ) / 10000) / deltaNeg 2 := by norm_num [deltaNeg_eq, delta]; nlinarith [hr.2]
    have hl1m : Real.log (1 - 2 * r * ((-297 : ℝ) / 10000) / deltaNeg 2) ≤ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-297 : ℝ) / 10000) / deltaNeg 2) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; nlinarith [hr.1]) h1le
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    nlinarith [hr.2]
  have hhL : ∀ S1 ∈ Set.Icc ((7697 : ℝ) / 10000) ((7899 : ℝ) / 10000), hAgent1 S1 ((-97 : ℝ) / 100) < 0 := by
    intro S1 hS1
    unfold hAgent1
    have hl1 : (-390197273 : ℝ) / 100000000 ≤ Real.log (1 + ((-97 : ℝ) / 100) / deltaNeg 1) ∧ Real.log (1 + ((-97 : ℝ) / 100) / deltaNeg 1) ≤ (-195098633 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-97 : ℝ) / 100) / deltaNeg 1) (y := (128 : ℝ) / 99) (-6) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (128 : ℝ) / 99) (lo := (64227603 : ℝ) / 250000000) (hi := (51382083 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (25356051 : ℝ) / 25000000 ≤ Real.log (1 + (((7697 : ℝ) / 10000) - ((-97 : ℝ) / 100)) / deltaNeg 1) ∧ Real.log (1 + (((7697 : ℝ) / 10000) - ((-97 : ℝ) / 100)) / deltaNeg 1) ≤ (50712103 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((7697 : ℝ) / 10000) - ((-97 : ℝ) / 100)) / deltaNeg 1) (y := (3033 : ℝ) / 2200) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (3033 : ℝ) / 2200) (lo := (321094867 : ℝ) / 1000000000) (hi := (32109487 : ℝ) / 100000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hle : 1 + (((7697 : ℝ) / 10000) - ((-97 : ℝ) / 100)) / deltaNeg 1 ≤ 1 + (S1 - ((-97 : ℝ) / 100)) / deltaNeg 1 := by have := div_le_div_of_nonneg_right (by linarith [hS1.1] : ((7697 : ℝ) / 10000) - ((-97 : ℝ) / 100) ≤ S1 - ((-97 : ℝ) / 100)) (deltaNeg_pos 1).le; linarith
    have hlm : Real.log (1 + (((7697 : ℝ) / 10000) - ((-97 : ℝ) / 100)) / deltaNeg 1) ≤ Real.log (1 + (S1 - ((-97 : ℝ) / 100)) / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) hle
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith [hS1.1]
  have hhH : ∀ S1 ∈ Set.Icc ((7697 : ℝ) / 10000) ((7899 : ℝ) / 10000), 0 < hAgent1 S1 ((-19 : ℝ) / 20) := by
    intro S1 hS1
    unfold hAgent1
    have hl1 : (-160441277 : ℝ) / 50000000 ≤ Real.log (1 + ((-19 : ℝ) / 20) / deltaNeg 1) ∧ Real.log (1 + ((-19 : ℝ) / 20) / deltaNeg 1) ≤ (-80220637 : ℝ) / 25000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-19 : ℝ) / 20) / deltaNeg 1) (y := (128 : ℝ) / 99) (-5) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (128 : ℝ) / 99) (lo := (64227603 : ℝ) / 250000000) (hi := (51382083 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (101431531 : ℝ) / 100000000 ≤ Real.log (1 + (((7899 : ℝ) / 10000) - ((-19 : ℝ) / 20)) / deltaNeg 1) ∧ Real.log (1 + (((7899 : ℝ) / 10000) - ((-19 : ℝ) / 20)) / deltaNeg 1) ≤ (101431533 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((7899 : ℝ) / 10000) - ((-19 : ℝ) / 20)) / deltaNeg 1) (y := (27299 : ℝ) / 19800) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (27299 : ℝ) / 19800) (lo := (80292033 : ℝ) / 250000000) (hi := (64233627 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hle : 1 + (S1 - ((-19 : ℝ) / 20)) / deltaNeg 1 ≤ 1 + (((7899 : ℝ) / 10000) - ((-19 : ℝ) / 20)) / deltaNeg 1 := by have := div_le_div_of_nonneg_right (by linarith [hS1.2] : S1 - ((-19 : ℝ) / 20) ≤ ((7899 : ℝ) / 10000) - ((-19 : ℝ) / 20)) (deltaNeg_pos 1).le; linarith
    have hlm : Real.log (1 + (S1 - ((-19 : ℝ) / 20)) / deltaNeg 1) ≤ Real.log (1 + (((7899 : ℝ) / 10000) - ((-19 : ℝ) / 20)) / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith [hS1.1]) hle
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith [hS1.2]
  obtain ⟨r, u0, u2, v, hr, h0m, h2m, hvm, _, _, z, hNash, hz0⟩ := exists_nashEq_on_bracket'
    (a := (21 : ℝ) / 25) (b := (43 : ℝ) / 50)
    (u0L := (-19 : ℝ) / 25) (u0H := (-37 : ℝ) / 50)
    (u2L := (-299 : ℝ) / 10000) (u2H := (-297 : ℝ) / 10000)
    (vL := (-97 : ℝ) / 100) (vH := (-19 : ℝ) / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta]) (by norm_num)
    (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta]) (by norm_num)
    (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta])
    hf0L hf0H hf2L hf2H
    (fun r hr u0 u2 h0m h2m _ _ => by
      have hmul : r * (-(u0 + u2)) ≤ ((43 : ℝ) / 50) * ((7899 : ℝ) / 10000) :=
        mul_le_mul hr.2 (by linarith [h0m.1, h2m.1]) (by linarith [h0m.2, h2m.2]) (by linarith [hr.1])
      norm_num [deltaNeg_eq, delta] at hmul ⊢
      linarith)
    (fun S1 hS1 => hhL S1 ⟨by linarith [hS1.1], by linarith [hS1.2]⟩)
    (fun S1 hS1 => hhH S1 ⟨by linarith [hS1.1], by linarith [hS1.2]⟩)
    (fun u0 u2 v h0m h2m hvm hf0 hf2 hh => g_pos_at_a2 u0 u2 v h0m h2m hvm hf0 hf2 hh)
    (fun u0 u2 v h0m h2m hvm hf0 hf2 hh => g_neg_at_b2 u0 u2 v h0m h2m hvm hf0 hf2 hh)
  refine ⟨z, hNash, ?_⟩
  rw [hz0]
  have hCs00 : (133797 : ℝ) / 100000 ≤ Cstar 0 0 := by
    unfold Cstar; rw [ybar1_0_eq, y1_00_eq, y1_10_eq, y1_20_eq]
    have h1 := log_two_bounds; have h2 := log_10000_8499_bounds; have h6 := log_4150_2833_bounds
    norm_num [C1, delta]; linarith
  have hc00_le : -2 * r * u0 ≤ -2 * ((43 : ℝ) / 50) * ((-19 : ℝ) / 25) := by
    have : r * (-u0) ≤ ((43 : ℝ) / 50) * (-((-19 : ℝ) / 25)) :=
      mul_le_mul hr.2 (by linarith [h0m.1]) (by linarith [h0m.2]) (by linarith [hr.1])
    linarith
  have hc10_ge : -((43 : ℝ) / 50) * ((7899 : ℝ) / 10000) ≤ -r * (-(u0 + u2)) := by
    have : r * (-(u0 + u2)) ≤ ((43 : ℝ) / 50) * ((7899 : ℝ) / 10000) :=
      mul_le_mul hr.2 (by linarith [h0m.1, h2m.1]) (by linarith [h0m.2, h2m.2]) (by linarith [hr.1])
    linarith
  have hc20_ge : -2 * ((21 : ℝ) / 25) * ((-297 : ℝ) / 10000) ≤ -2 * r * u2 := by
    have : ((21 : ℝ) / 25) * (-((-297 : ℝ) / 10000)) ≤ r * (-u2) :=
      mul_le_mul hr.1 (by linarith [h2m.2]) (by norm_num) (by linarith [hr.1])
    linarith
  have hy00_le : Real.log (1 - 2 * r * u0 / deltaNeg 0) ≤ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-19 : ℝ) / 25) / deltaNeg 0) :=
    Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith [mul_neg_of_pos_of_neg (by linarith [hr.1] : 0 < 2 * r) (by linarith [h0m.2] : u0 < 0)])
      (by have := div_le_div_of_nonneg_right hc00_le (deltaNeg_pos 0).le
          have heq1 : 1 - 2 * r * u0 / deltaNeg 0 = 1 + (-2 * r * u0) / deltaNeg 0 := by ring
          have heq2 : 1 - 2 * ((43 : ℝ) / 50) * ((-19 : ℝ) / 25) / deltaNeg 0 = 1 + (-2 * ((43 : ℝ) / 50) * ((-19 : ℝ) / 25)) / deltaNeg 0 := by ring
          rw [heq1, heq2]; linarith)
  have hy10_ge : Real.log (1 + (-((43 : ℝ) / 50) * ((7899 : ℝ) / 10000)) / deltaNeg 1) ≤ Real.log (1 + (-r * (-(u0 + u2))) / deltaNeg 1) :=
    Real.log_le_log (by norm_num [deltaNeg_eq, delta])
      (by have := div_le_div_of_nonneg_right hc10_ge (deltaNeg_pos 1).le; linarith)
  have hy20_ge : Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-297 : ℝ) / 10000) / deltaNeg 2) ≤ Real.log (1 - 2 * r * u2 / deltaNeg 2) :=
    Real.log_le_log (by norm_num [deltaNeg_eq, delta])
      (by have := div_le_div_of_nonneg_right hc20_ge (deltaNeg_pos 2).le
          have heq1 : 1 - 2 * ((21 : ℝ) / 25) * ((-297 : ℝ) / 10000) / deltaNeg 2 = 1 + (-2 * ((21 : ℝ) / 25) * ((-297 : ℝ) / 10000)) / deltaNeg 2 := by ring
          have heq2 : 1 - 2 * r * u2 / deltaNeg 2 = 1 + (-2 * r * u2) / deltaNeg 2 := by ring
          rw [heq1, heq2]; linarith)
  have hy00_v : (841741 : ℝ) / 1000000 ≤ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-19 : ℝ) / 25) / deltaNeg 0) ∧ Real.log (1 - 2 * ((43 : ℝ) / 50) * ((-19 : ℝ) / 25) / deltaNeg 0) ≤ (420871 : ℝ) / 500000 := by
    have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((43 : ℝ) / 50) * ((-19 : ℝ) / 25) / deltaNeg 0) (y := (5743 : ℝ) / 4950) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
    rw [hfac]
    have hy := log_bounds_of_ge_one 4 (x := (5743 : ℝ) / 4950) (lo := (4643567 : ℝ) / 31250000) (hi := (148594147 : ℝ) / 1000000000) (by norm_num)
      (by norm_num [atanhSum, Finset.sum_range_succ])
      (by norm_num [atanhSum, Finset.sum_range_succ])
    constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
  have hy10_v : (-1158923 : ℝ) / 1000000 ≤ Real.log (1 + (-((43 : ℝ) / 50) * ((7899 : ℝ) / 10000)) / deltaNeg 1) ∧ Real.log (1 + (-((43 : ℝ) / 50) * ((7899 : ℝ) / 10000)) / deltaNeg 1) ≤ (-579461 : ℝ) / 500000 := by
    have hfac := log_eq_zpow_two_mul (x := 1 + (-((43 : ℝ) / 50) * ((7899 : ℝ) / 10000)) / deltaNeg 1) (y := (51781 : ℝ) / 41250) (-2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
    rw [hfac]
    have hy := log_bounds_of_ge_one 4 (x := (51781 : ℝ) / 41250) (lo := (56843043 : ℝ) / 250000000) (hi := (9094887 : ℝ) / 40000000) (by norm_num)
      (by norm_num [atanhSum, Finset.sum_range_succ])
      (by norm_num [atanhSum, Finset.sum_range_succ])
    constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
  have hy20_v : (122441 : ℝ) / 125000 ≤ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-297 : ℝ) / 10000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((21 : ℝ) / 25) * ((-297 : ℝ) / 10000) / deltaNeg 2) ≤ (979529 : ℝ) / 1000000 := by
    have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((21 : ℝ) / 25) * ((-297 : ℝ) / 10000) / deltaNeg 2) (y := (3329 : ℝ) / 2500) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
    rw [hfac]
    have hy := log_bounds_of_ge_one 5 (x := (3329 : ℝ) / 2500) (lo := (11455249 : ℝ) / 40000000) (hi := (71595307 : ℝ) / 250000000) (by norm_num)
      (by norm_num [atanhSum, Finset.sum_range_succ])
      (by norm_num [atanhSum, Finset.sum_range_succ])
    constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
  have hd0 : delta 0 = 1 / 100 := by norm_num [delta]
  have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
  have hd2 : delta 2 = 97 / 100 := by norm_num [delta]
  rw [hd0, hd1, hd2]
  linarith

lemma g_pos_at_a3 (u0 u2 v : ℝ)
    (hu0_in : u0 ∈ Set.Icc ((-67 : ℝ) / 250) ((-267 : ℝ) / 1000))
    (hu2_in : u2 ∈ Set.Icc ((-597 : ℝ) / 20000) ((-2983 : ℝ) / 100000))
    (hv_in  : v  ∈ Set.Icc ((-7304910653188982439911 : ℝ) / 7378697629483820646400) ((-1826227663297245609959 : ℝ) / 1844674407370955161600))
    (hf0 : fAgent 0 K0 ((3327 : ℝ) / 1000) u0 = 0)
    (hf2 : fAgent 2 K2 ((3327 : ℝ) / 1000) u2 = 0)
    (hh  : hAgent1 (-(u0 + u2)) v = 0) :
    0 < gVal ((3327 : ℝ) / 1000) (-((3327 : ℝ) / 1000) * (-(u0 + u2))) v := by
  have hf0L : 0 < fAgent 0 K0 ((3327 : ℝ) / 1000) ((-267713 : ℝ) / 1000000) := by
    unfold fAgent
    have hl1 : (102938933 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-267713 : ℝ) / 1000000) / deltaNeg 0) ∧ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-267713 : ℝ) / 1000000) / deltaNeg 0) ≤ (12867367 : ℝ) / 12500000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((3327 : ℝ) / 1000) * ((-267713 : ℝ) / 1000000) / deltaNeg 0) (y := (461893717 : ℝ) / 330000000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (461893717 : ℝ) / 330000000) (lo := (336242159 : ℝ) / 1000000000) (hi := (168121081 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-31528239 : ℝ) / 100000000 ≤ Real.log (1 + ((-267713 : ℝ) / 1000000) / deltaNeg 0) ∧ Real.log (1 + ((-267713 : ℝ) / 1000000) / deltaNeg 0) ≤ (-31528237 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-267713 : ℝ) / 1000000) / deltaNeg 0) (y := (722287 : ℝ) / 495000) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 6 (x := (722287 : ℝ) / 495000) (lo := (377864803 : ℝ) / 1000000000) (hi := (188932403 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (120207099 : ℝ) / 100000000 ≤ Real.log ((3327 : ℝ) / 1000) ∧ Real.log ((3327 : ℝ) / 1000) ≤ (120207101 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := (3327 : ℝ) / 1000) (y := (3327 : ℝ) / 2000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (3327 : ℝ) / 2000) (lo := (101784763 : ℝ) / 200000000) (hi := (254461909 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf0H : fAgent 0 K0 ((3327 : ℝ) / 1000) ((-4183 : ℝ) / 15625) < 0 := by
    unfold fAgent
    have hl1 : (102938693 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-4183 : ℝ) / 15625) / deltaNeg 0) ∧ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-4183 : ℝ) / 15625) / deltaNeg 0) ≤ (12867337 : ℝ) / 12500000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((3327 : ℝ) / 1000) * ((-4183 : ℝ) / 15625) / deltaNeg 0) (y := (3608536 : ℝ) / 2578125) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (3608536 : ℝ) / 2578125) (lo := (168119879 : ℝ) / 500000000) (hi := (336239761 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-31528101 : ℝ) / 100000000 ≤ Real.log (1 + ((-4183 : ℝ) / 15625) / deltaNeg 0) ∧ Real.log (1 + ((-4183 : ℝ) / 15625) / deltaNeg 0) ≤ (-15764049 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-4183 : ℝ) / 15625) / deltaNeg 0) (y := (90286 : ℝ) / 61875) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 6 (x := (90286 : ℝ) / 61875) (lo := (377866187 : ℝ) / 1000000000) (hi := (37786619 : ℝ) / 100000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (120207099 : ℝ) / 100000000 ≤ Real.log ((3327 : ℝ) / 1000) ∧ Real.log ((3327 : ℝ) / 1000) ≤ (120207101 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := (3327 : ℝ) / 1000) (y := (3327 : ℝ) / 2000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (3327 : ℝ) / 2000) (lo := (101784763 : ℝ) / 200000000) (hi := (254461909 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf2L : 0 < fAgent 2 K2 ((3327 : ℝ) / 1000) ((-29841 : ℝ) / 1000000) := by
    unfold fAgent
    have hl1 : (101530509 : ℝ) / 50000000 ≤ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-29841 : ℝ) / 1000000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-29841 : ℝ) / 1000000) / deltaNeg 2) ≤ (203061021 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((3327 : ℝ) / 1000) * ((-29841 : ℝ) / 1000000) / deltaNeg 2) (y := (38093669 : ℝ) / 20000000) (2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (38093669 : ℝ) / 20000000) (lo := (25772633 : ℝ) / 40000000) (hi := (161078957 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-262002427 : ℝ) / 50000000 ≤ Real.log (1 + ((-29841 : ℝ) / 1000000) / deltaNeg 2) ∧ Real.log (1 + ((-29841 : ℝ) / 1000000) / deltaNeg 2) ≤ (-104800969 : ℝ) / 20000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-29841 : ℝ) / 1000000) / deltaNeg 2) (y := (848 : ℝ) / 625) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (848 : ℝ) / 625) (lo := (61025797 : ℝ) / 200000000) (hi := (76282247 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (120207099 : ℝ) / 100000000 ≤ Real.log ((3327 : ℝ) / 1000) ∧ Real.log ((3327 : ℝ) / 1000) ≤ (120207101 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := (3327 : ℝ) / 1000) (y := (3327 : ℝ) / 2000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (3327 : ℝ) / 2000) (lo := (101784763 : ℝ) / 200000000) (hi := (254461909 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf2H : fAgent 2 K2 ((3327 : ℝ) / 1000) ((-373 : ℝ) / 12500) < 0 := by
    unfold fAgent
    have hl1 : (203058107 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-373 : ℝ) / 12500) / deltaNeg 2) ∧ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-373 : ℝ) / 12500) / deltaNeg 2) ≤ (20305811 : ℝ) / 10000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((3327 : ℝ) / 1000) * ((-373 : ℝ) / 12500) / deltaNeg 2) (y := (476157 : ℝ) / 250000) (2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (476157 : ℝ) / 250000) (lo := (80535839 : ℝ) / 125000000) (hi := (128857343 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-523377893 : ℝ) / 100000000 ≤ Real.log (1 + ((-373 : ℝ) / 12500) / deltaNeg 2) ∧ Real.log (1 + ((-373 : ℝ) / 12500) / deltaNeg 2) ≤ (-523377883 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-373 : ℝ) / 12500) / deltaNeg 2) (y := (512 : ℝ) / 375) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (512 : ℝ) / 375) (lo := (155699299 : ℝ) / 500000000) (hi := (311398601 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (120207099 : ℝ) / 100000000 ≤ Real.log ((3327 : ℝ) / 1000) ∧ Real.log ((3327 : ℝ) / 1000) ≤ (120207101 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := (3327 : ℝ) / 1000) (y := (3327 : ℝ) / 2000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (3327 : ℝ) / 2000) (lo := (101784763 : ℝ) / 200000000) (hi := (254461909 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hhL : hAgent1 ((18597 : ℝ) / 62500) ((-7304910653188982439911 : ℝ) / 7378697629483820646400) < 0 := by
    unfold hAgent1
    have hl1 : (-4712395859 : ℝ) / 100000000 ≤ Real.log (1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) ∧ Real.log (1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) ≤ (-471239579 : ℝ) / 10000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) (y := (100 : ℝ) / 99) (-68) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 2 (x := (100 : ℝ) / 99) (lo := (5025167 : ℝ) / 500000000) (hi := (10050337 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (83315151 : ℝ) / 100000000 ≤ Real.log (1 + (((18597 : ℝ) / 62500) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) ∧ Real.log (1 + (((18597 : ℝ) / 62500) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) ≤ (83315153 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((18597 : ℝ) / 62500) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) (y := (10503354714641334175515383 : ℝ) / 9131138316486228049920000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (10503354714641334175515383 : ℝ) / 9131138316486228049920000) (lo := (8750271 : ℝ) / 62500000) (hi := (140004339 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have hhH : 0 < hAgent1 ((148777 : ℝ) / 500000) ((-913113831648622804967 : ℝ) / 922337203685477580800) := by
    unfold hAgent1
    have hl1 : (-2252225851 : ℝ) / 50000000 ≤ Real.log (1 + ((-913113831648622804967 : ℝ) / 922337203685477580800) / deltaNeg 1) ∧ Real.log (1 + ((-913113831648622804967 : ℝ) / 922337203685477580800) / deltaNeg 1) ≤ (-1126112909 : ℝ) / 25000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-913113831648622804967 : ℝ) / 922337203685477580800) / deltaNeg 1) (y := (100 : ℝ) / 99) (-65) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 2 (x := (100 : ℝ) / 99) (lo := (5025167 : ℝ) / 500000000) (hi := (10050337 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (83315239 : ℝ) / 100000000 ≤ Real.log (1 + (((148777 : ℝ) / 500000) - ((-913113831648622804967 : ℝ) / 922337203685477580800)) / deltaNeg 1) ∧ Real.log (1 + (((148777 : ℝ) / 500000) - ((-913113831648622804967 : ℝ) / 922337203685477580800)) / deltaNeg 1) ≤ (83315241 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((148777 : ℝ) / 500000) - ((-913113831648622804967 : ℝ) / 922337203685477580800)) / deltaNeg 1) (y := (437640164083890459590909 : ℝ) / 380464096520259502080000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (437640164083890459590909 : ℝ) / 380464096520259502080000) (lo := (70002607 : ℝ) / 500000000) (hi := (140005217 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have hg_box : ∀ c10 v, (-494981079 : ℝ) / 500000000 ≤ c10 → c10 ≤ (-61872219 : ℝ) / 62500000 → (-7304910653188982439911 : ℝ) / 7378697629483820646400 ≤ v → v ≤ (-913113831648622804967 : ℝ) / 922337203685477580800 → 0 < gVal ((3327 : ℝ) / 1000) c10 v := by
    intro c10 v hcL hcH hvL hvH
    unfold gVal
    have hlc : (-1017204077 : ℝ) / 100000000 ≤ Real.log (1 + ((-494981079 : ℝ) / 500000000) / deltaNeg 1) ∧ Real.log (1 + ((-494981079 : ℝ) / 500000000) / deltaNeg 1) ≤ (-1017204061 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-494981079 : ℝ) / 500000000) / deltaNeg 1) (y := (3229184 : ℝ) / 2578125) (-15) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (3229184 : ℝ) / 2578125) (lo := (112583541 : ℝ) / 500000000) (hi := (45033417 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlv : (-2252225851 : ℝ) / 50000000 ≤ Real.log (1 + ((-913113831648622804967 : ℝ) / 922337203685477580800) / deltaNeg 1) ∧ Real.log (1 + ((-913113831648622804967 : ℝ) / 922337203685477580800) / deltaNeg 1) ≤ (-1126112909 : ℝ) / 25000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-913113831648622804967 : ℝ) / 922337203685477580800) / deltaNeg 1) (y := (100 : ℝ) / 99) (-65) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 2 (x := (100 : ℝ) / 99) (lo := (5025167 : ℝ) / 500000000) (hi := (10050337 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (120207099 : ℝ) / 100000000 ≤ Real.log ((3327 : ℝ) / 1000) ∧ Real.log ((3327 : ℝ) / 1000) ≤ (120207101 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := (3327 : ℝ) / 1000) (y := (3327 : ℝ) / 2000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (3327 : ℝ) / 2000) (lo := (101784763 : ℝ) / 200000000) (hi := (254461909 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK1 := K1_bounds
    have hL := Lconst_bounds
    have hlmc : Real.log (1 + ((-494981079 : ℝ) / 500000000) / deltaNeg 1) ≤ Real.log (1 + c10 / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) (by have := div_le_div_of_nonneg_right hcL (deltaNeg_pos 1).le; linarith)
    have hlmv : Real.log (1 + v / deltaNeg 1) ≤ Real.log (1 + ((-913113831648622804967 : ℝ) / 922337203685477580800) / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith) (by have := div_le_div_of_nonneg_right hvH (deltaNeg_pos 1).le; linarith)
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have ha0 : StrictAntiOn (fAgent 0 K0 ((3327 : ℝ) / 1000)) (Set.Icc ((-67 : ℝ) / 250) ((-267 : ℝ) / 1000)) :=
    fAgent_strictAntiOn 0 K0 (by norm_num) (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta])
  have ha2 : StrictAntiOn (fAgent 2 K2 ((3327 : ℝ) / 1000)) (Set.Icc ((-597 : ℝ) / 20000) ((-2983 : ℝ) / 100000)) :=
    fAgent_strictAntiOn 2 K2 (by norm_num) (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta])
  have hu0L : (-267713 : ℝ) / 1000000 ≤ u0 := by
    by_contra hlt; push Not at hlt
    have := ha0.antitoneOn hu0_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt); linarith
  have hu0H : u0 ≤ (-4183 : ℝ) / 15625 := by
    by_contra hlt; push Not at hlt
    have := ha0.antitoneOn ⟨by norm_num, by norm_num⟩ hu0_in (le_of_lt hlt); linarith
  have hu2L : (-29841 : ℝ) / 1000000 ≤ u2 := by
    by_contra hlt; push Not at hlt
    have := ha2.antitoneOn hu2_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt); linarith
  have hu2H : u2 ≤ (-373 : ℝ) / 12500 := by
    by_contra hlt; push Not at hlt
    have := ha2.antitoneOn ⟨by norm_num, by norm_num⟩ hu2_in (le_of_lt hlt); linarith
  have hSL : (18597 : ℝ) / 62500 ≤ -(u0 + u2) := by linarith
  have hSH : -(u0 + u2) ≤ (148777 : ℝ) / 500000 := by linarith
  have hhm : StrictMonoOn (hAgent1 (-(u0 + u2))) (Set.Icc ((-7304910653188982439911 : ℝ) / 7378697629483820646400) ((-1826227663297245609959 : ℝ) / 1844674407370955161600)) :=
    hAgent1_strictMonoOn (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta]; linarith)
  have hvL_le : (-7304910653188982439911 : ℝ) / 7378697629483820646400 ≤ v := by
    by_contra hlt; push Not at hlt
    have h1 := hhm.monotoneOn hv_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt)
    have h2 : hAgent1 (-(u0 + u2)) ((-7304910653188982439911 : ℝ) / 7378697629483820646400) ≤ hAgent1 ((18597 : ℝ) / 62500) ((-7304910653188982439911 : ℝ) / 7378697629483820646400) := by
      unfold hAgent1
      have hw_arg : 1 + (((18597 : ℝ) / 62500) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1 ≤ 1 + (-(u0 + u2) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1 := by
        have := div_le_div_of_nonneg_right (by linarith : ((18597 : ℝ) / 62500) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400) ≤ -(u0 + u2) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) (deltaNeg_pos 1).le
        linarith
      have hw := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) hw_arg
      have hd1_pos : 0 < delta 1 := delta_pos 1
      nlinarith
    linarith
  have hvH_le : v ≤ (-913113831648622804967 : ℝ) / 922337203685477580800 := by
    linarith [hv_in.2]
  exact hg_box _ _ (by linarith) (by linarith) hvL_le hvH_le

lemma g_neg_at_b3 (u0 u2 v : ℝ)
    (hu0_in : u0 ∈ Set.Icc ((-67 : ℝ) / 250) ((-267 : ℝ) / 1000))
    (hu2_in : u2 ∈ Set.Icc ((-597 : ℝ) / 20000) ((-2983 : ℝ) / 100000))
    (hv_in  : v  ∈ Set.Icc ((-7304910653188982439911 : ℝ) / 7378697629483820646400) ((-1826227663297245609959 : ℝ) / 1844674407370955161600))
    (hf0 : fAgent 0 K0 ((8319 : ℝ) / 2500) u0 = 0)
    (hf2 : fAgent 2 K2 ((8319 : ℝ) / 2500) u2 = 0)
    (hh  : hAgent1 (-(u0 + u2)) v = 0) :
    gVal ((8319 : ℝ) / 2500) (-((8319 : ℝ) / 2500) * (-(u0 + u2))) v < 0 := by
  have hf0L : 0 < fAgent 0 K0 ((8319 : ℝ) / 2500) ((-267671 : ℝ) / 1000000) := by
    unfold fAgent
    have hl1 : (102940439 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-267671 : ℝ) / 1000000) / deltaNeg 0) ∧ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-267671 : ℝ) / 1000000) / deltaNeg 0) ≤ (51470221 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((8319 : ℝ) / 2500) * ((-267671 : ℝ) / 1000000) / deltaNeg 0) (y := (1154751683 : ℝ) / 825000000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (1154751683 : ℝ) / 825000000) (lo := (336257219 : ℝ) / 1000000000) (hi := (168128611 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-3940303 : ℝ) / 12500000 ≤ Real.log (1 + ((-267671 : ℝ) / 1000000) / deltaNeg 0) ∧ Real.log (1 + ((-267671 : ℝ) / 1000000) / deltaNeg 0) ≤ (-15761211 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-267671 : ℝ) / 1000000) / deltaNeg 0) (y := (722329 : ℝ) / 495000) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 6 (x := (722329 : ℝ) / 495000) (lo := (7558459 : ℝ) / 20000000) (hi := (377922953 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (30056283 : ℝ) / 25000000 ≤ Real.log ((8319 : ℝ) / 2500) ∧ Real.log ((8319 : ℝ) / 2500) ≤ (60112567 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (8319 : ℝ) / 2500) (y := (8319 : ℝ) / 5000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (8319 : ℝ) / 5000) (lo := (509104141 : ℝ) / 1000000000) (hi := (31819009 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf0H : fAgent 0 K0 ((8319 : ℝ) / 2500) ((-2676709 : ℝ) / 10000000) < 0 := by
    unfold fAgent
    have hl1 : (20588083 : ℝ) / 20000000 ≤ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-2676709 : ℝ) / 10000000) / deltaNeg 0) ∧ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-2676709 : ℝ) / 10000000) / deltaNeg 0) ≤ (51470209 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((8319 : ℝ) / 2500) * ((-2676709 : ℝ) / 10000000) / deltaNeg 0) (y := (11547514057 : ℝ) / 8250000000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (11547514057 : ℝ) / 8250000000) (lo := (336256979 : ℝ) / 1000000000) (hi := (168128491 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-31522411 : ℝ) / 100000000 ≤ Real.log (1 + ((-2676709 : ℝ) / 10000000) / deltaNeg 0) ∧ Real.log (1 + ((-2676709 : ℝ) / 10000000) / deltaNeg 0) ≤ (-3940301 : ℝ) / 12500000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-2676709 : ℝ) / 10000000) / deltaNeg 0) (y := (7223291 : ℝ) / 4950000) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 6 (x := (7223291 : ℝ) / 4950000) (lo := (23620193 : ℝ) / 62500000) (hi := (377923091 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (30056283 : ℝ) / 25000000 ≤ Real.log ((8319 : ℝ) / 2500) ∧ Real.log ((8319 : ℝ) / 2500) ≤ (60112567 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (8319 : ℝ) / 2500) (y := (8319 : ℝ) / 5000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (8319 : ℝ) / 5000) (lo := (509104141 : ℝ) / 1000000000) (hi := (31819009 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf2L : 0 < fAgent 2 K2 ((8319 : ℝ) / 2500) ((-149203 : ℝ) / 5000000) := by
    unfold fAgent
    have hl1 : (203075519 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-149203 : ℝ) / 5000000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-149203 : ℝ) / 5000000) / deltaNeg 2) ≤ (203075523 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((8319 : ℝ) / 2500) * ((-149203 : ℝ) / 5000000) / deltaNeg 2) (y := (476239919 : ℝ) / 250000000) (2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (476239919 : ℝ) / 250000000) (lo := (644460839 : ℝ) / 1000000000) (hi := (322230421 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-261876799 : ℝ) / 50000000 ≤ Real.log (1 + ((-149203 : ℝ) / 5000000) / deltaNeg 2) ∧ Real.log (1 + ((-149203 : ℝ) / 5000000) / deltaNeg 2) ≤ (-130938397 : ℝ) / 25000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-149203 : ℝ) / 5000000) / deltaNeg 2) (y := (12752 : ℝ) / 9375) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (12752 : ℝ) / 9375) (lo := (307641549 : ℝ) / 1000000000) (hi := (19227597 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (30056283 : ℝ) / 25000000 ≤ Real.log ((8319 : ℝ) / 2500) ∧ Real.log ((8319 : ℝ) / 2500) ≤ (60112567 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (8319 : ℝ) / 2500) (y := (8319 : ℝ) / 5000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (8319 : ℝ) / 5000) (lo := (509104141 : ℝ) / 1000000000) (hi := (31819009 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hf2H : fAgent 2 K2 ((8319 : ℝ) / 2500) ((-59681 : ℝ) / 2000000) < 0 := by
    unfold fAgent
    have hl1 : (50768807 : ℝ) / 25000000 ≤ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-59681 : ℝ) / 2000000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-59681 : ℝ) / 2000000) / deltaNeg 2) ≤ (6346101 : ℝ) / 3125000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((8319 : ℝ) / 2500) * ((-59681 : ℝ) / 2000000) / deltaNeg 2) (y := (190495413 : ℝ) / 100000000) (2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (190495413 : ℝ) / 100000000) (lo := (80557241 : ℝ) / 125000000) (hi := (644457931 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-261845441 : ℝ) / 50000000 ≤ Real.log (1 + ((-59681 : ℝ) / 2000000) / deltaNeg 2) ∧ Real.log (1 + ((-59681 : ℝ) / 2000000) / deltaNeg 2) ≤ (-523690873 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-59681 : ℝ) / 2000000) / deltaNeg 2) (y := (2552 : ℝ) / 1875) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (2552 : ℝ) / 1875) (lo := (61653741 : ℝ) / 200000000) (hi := (77067177 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (30056283 : ℝ) / 25000000 ≤ Real.log ((8319 : ℝ) / 2500) ∧ Real.log ((8319 : ℝ) / 2500) ≤ (60112567 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (8319 : ℝ) / 2500) (y := (8319 : ℝ) / 5000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (8319 : ℝ) / 5000) (lo := (509104141 : ℝ) / 1000000000) (hi := (31819009 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    linarith
  have hhL : hAgent1 ((1487557 : ℝ) / 5000000) ((-7304910653188982439911 : ℝ) / 7378697629483820646400) < 0 := by
    unfold hAgent1
    have hl1 : (-4712395859 : ℝ) / 100000000 ≤ Real.log (1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) ∧ Real.log (1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) ≤ (-471239579 : ℝ) / 10000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) (y := (100 : ℝ) / 99) (-68) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 2 (x := (100 : ℝ) / 99) (lo := (5025167 : ℝ) / 500000000) (hi := (10050337 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (10414171 : ℝ) / 12500000 ≤ Real.log (1 + (((1487557 : ℝ) / 5000000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) ∧ Real.log (1 + (((1487557 : ℝ) / 5000000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) ≤ (83313371 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((1487557 : ℝ) / 5000000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) (y := (52515837400944930117832403 : ℝ) / 45655691582431140249600000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (52515837400944930117832403 : ℝ) / 45655691582431140249600000) (lo := (139986509 : ℝ) / 1000000000) (hi := (8749157 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have hhH : 0 < hAgent1 ((743779 : ℝ) / 2500000) ((-913113831648622804967 : ℝ) / 922337203685477580800) := by
    unfold hAgent1
    have hl1 : (-2252225851 : ℝ) / 50000000 ≤ Real.log (1 + ((-913113831648622804967 : ℝ) / 922337203685477580800) / deltaNeg 1) ∧ Real.log (1 + ((-913113831648622804967 : ℝ) / 922337203685477580800) / deltaNeg 1) ≤ (-1126112909 : ℝ) / 25000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-913113831648622804967 : ℝ) / 922337203685477580800) / deltaNeg 1) (y := (100 : ℝ) / 99) (-65) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 2 (x := (100 : ℝ) / 99) (lo := (5025167 : ℝ) / 500000000) (hi := (10050337 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (83313377 : ℝ) / 100000000 ≤ Real.log (1 + (((743779 : ℝ) / 2500000) - ((-913113831648622804967 : ℝ) / 922337203685477580800)) / deltaNeg 1) ∧ Real.log (1 + (((743779 : ℝ) / 2500000) - ((-913113831648622804967 : ℝ) / 922337203685477580800)) / deltaNeg 1) ≤ (83313379 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((743779 : ℝ) / 2500000) - ((-913113831648622804967 : ℝ) / 922337203685477580800)) / deltaNeg 1) (y := (596770931961715324371289 : ℝ) / 518814677073081139200000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (596770931961715324371289 : ℝ) / 518814677073081139200000) (lo := (139986597 : ℝ) / 1000000000) (hi := (699933 : ℝ) / 5000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have hg_box : ∀ c10 v, (-6187497501 : ℝ) / 6250000000 ≤ c10 → c10 ≤ (-12374986683 : ℝ) / 12500000000 → (-7304910653188982439911 : ℝ) / 7378697629483820646400 ≤ v → v ≤ (-913113831648622804967 : ℝ) / 922337203685477580800 → gVal ((8319 : ℝ) / 2500) c10 v < 0 := by
    intro c10 v hcL hcH hvL hvH
    unfold gVal
    have hlc : (-274842953 : ℝ) / 20000000 ≤ Real.log (1 + ((-12374986683 : ℝ) / 12500000000) / deltaNeg 1) ∧ Real.log (1 + ((-12374986683 : ℝ) / 12500000000) / deltaNeg 1) ≤ (-1374214743 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-12374986683 : ℝ) / 12500000000) / deltaNeg 1) (y := (72728576 : ℝ) / 64453125) (-20) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 3 (x := (72728576 : ℝ) / 64453125) (lo := (60398079 : ℝ) / 500000000) (hi := (120796161 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlv : (-4712395859 : ℝ) / 100000000 ≤ Real.log (1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) ∧ Real.log (1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) ≤ (-471239579 : ℝ) / 10000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) (y := (100 : ℝ) / 99) (-68) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 2 (x := (100 : ℝ) / 99) (lo := (5025167 : ℝ) / 500000000) (hi := (10050337 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlr : (30056283 : ℝ) / 25000000 ≤ Real.log ((8319 : ℝ) / 2500) ∧ Real.log ((8319 : ℝ) / 2500) ≤ (60112567 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (8319 : ℝ) / 2500) (y := (8319 : ℝ) / 5000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (8319 : ℝ) / 5000) (lo := (509104141 : ℝ) / 1000000000) (hi := (31819009 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK1 := K1_bounds
    have hL := Lconst_bounds
    have hlmc : Real.log (1 + c10 / deltaNeg 1) ≤ Real.log (1 + ((-12374986683 : ℝ) / 12500000000) / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith) (by have := div_le_div_of_nonneg_right hcH (deltaNeg_pos 1).le; linarith)
    have hlmv : Real.log (1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) ≤ Real.log (1 + v / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) (by have := div_le_div_of_nonneg_right hvL (deltaNeg_pos 1).le; linarith)
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith
  have ha0 : StrictAntiOn (fAgent 0 K0 ((8319 : ℝ) / 2500)) (Set.Icc ((-67 : ℝ) / 250) ((-267 : ℝ) / 1000)) :=
    fAgent_strictAntiOn 0 K0 (by norm_num) (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta])
  have ha2 : StrictAntiOn (fAgent 2 K2 ((8319 : ℝ) / 2500)) (Set.Icc ((-597 : ℝ) / 20000) ((-2983 : ℝ) / 100000)) :=
    fAgent_strictAntiOn 2 K2 (by norm_num) (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta])
  have hu0L : (-267671 : ℝ) / 1000000 ≤ u0 := by
    by_contra hlt; push Not at hlt
    have := ha0.antitoneOn hu0_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt); linarith
  have hu0H : u0 ≤ (-2676709 : ℝ) / 10000000 := by
    by_contra hlt; push Not at hlt
    have := ha0.antitoneOn ⟨by norm_num, by norm_num⟩ hu0_in (le_of_lt hlt); linarith
  have hu2L : (-149203 : ℝ) / 5000000 ≤ u2 := by
    by_contra hlt; push Not at hlt
    have := ha2.antitoneOn hu2_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt); linarith
  have hu2H : u2 ≤ (-59681 : ℝ) / 2000000 := by
    by_contra hlt; push Not at hlt
    have := ha2.antitoneOn ⟨by norm_num, by norm_num⟩ hu2_in (le_of_lt hlt); linarith
  have hSL : (1487557 : ℝ) / 5000000 ≤ -(u0 + u2) := by linarith
  have hSH : -(u0 + u2) ≤ (743779 : ℝ) / 2500000 := by linarith
  have hhm : StrictMonoOn (hAgent1 (-(u0 + u2))) (Set.Icc ((-7304910653188982439911 : ℝ) / 7378697629483820646400) ((-1826227663297245609959 : ℝ) / 1844674407370955161600)) :=
    hAgent1_strictMonoOn (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta]; linarith)
  have hvL_le : (-7304910653188982439911 : ℝ) / 7378697629483820646400 ≤ v := by
    by_contra hlt; push Not at hlt
    have h1 := hhm.monotoneOn hv_in ⟨by norm_num, by norm_num⟩ (le_of_lt hlt)
    have h2 : hAgent1 (-(u0 + u2)) ((-7304910653188982439911 : ℝ) / 7378697629483820646400) ≤ hAgent1 ((1487557 : ℝ) / 5000000) ((-7304910653188982439911 : ℝ) / 7378697629483820646400) := by
      unfold hAgent1
      have hw_arg : 1 + (((1487557 : ℝ) / 5000000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1 ≤ 1 + (-(u0 + u2) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1 := by
        have := div_le_div_of_nonneg_right (by linarith : ((1487557 : ℝ) / 5000000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400) ≤ -(u0 + u2) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) (deltaNeg_pos 1).le
        linarith
      have hw := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) hw_arg
      have hd1_pos : 0 < delta 1 := delta_pos 1
      nlinarith
    linarith
  have hvH_le : v ≤ (-913113831648622804967 : ℝ) / 922337203685477580800 := by
    linarith [hv_in.2]
  exact hg_box _ _ (by linarith) (by linarith) hvL_le hvH_le

theorem exists_nashEq_z3 : ∃ z3 : Fin 4 → ℝ, IsNashEq z3 ∧ 0 < z3 0 := by
  have hf0L : ∀ r ∈ Set.Icc ((3327 : ℝ) / 1000) ((8319 : ℝ) / 2500), 0 < fAgent 0 K0 r ((-67 : ℝ) / 250) := by
    intro r hr
    unfold fAgent
    have hl1 : (51503909 : ℝ) / 50000000 ≤ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-67 : ℝ) / 250) / deltaNeg 0) ∧ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-67 : ℝ) / 250) / deltaNeg 0) ≤ (5150391 : ℝ) / 5000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((3327 : ℝ) / 1000) * ((-67 : ℝ) / 250) / deltaNeg 0) (y := (115553 : ℝ) / 82500) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (115553 : ℝ) / 82500) (lo := (84232751 : ℝ) / 250000000) (hi := (336931007 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-15783991 : ℝ) / 50000000 ≤ Real.log (1 + ((-67 : ℝ) / 250) / deltaNeg 0) ∧ Real.log (1 + ((-67 : ℝ) / 250) / deltaNeg 0) ≤ (-1578399 : ℝ) / 5000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-67 : ℝ) / 250) / deltaNeg 0) (y := (722 : ℝ) / 495) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 6 (x := (722 : ℝ) / 495) (lo := (3019739 : ℝ) / 8000000) (hi := (188733689 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlo : (30056283 : ℝ) / 25000000 ≤ Real.log ((8319 : ℝ) / 2500) ∧ Real.log ((8319 : ℝ) / 2500) ≤ (60112567 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (8319 : ℝ) / 2500) (y := (8319 : ℝ) / 5000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (8319 : ℝ) / 5000) (lo := (509104141 : ℝ) / 1000000000) (hi := (31819009 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hlogr : Real.log r ≤ Real.log ((8319 : ℝ) / 2500) := Real.log_le_log (by linarith [hr.1]) hr.2
    have h1le : 1 - 2 * ((3327 : ℝ) / 1000) * ((-67 : ℝ) / 250) / deltaNeg 0 ≤ 1 - 2 * r * ((-67 : ℝ) / 250) / deltaNeg 0 := by norm_num [deltaNeg_eq, delta]; nlinarith [hr.1]
    have hl1m : Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-67 : ℝ) / 250) / deltaNeg 0) ≤ Real.log (1 - 2 * r * ((-67 : ℝ) / 250) / deltaNeg 0) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) h1le
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    nlinarith [hr.1]
  have hf0H : ∀ r ∈ Set.Icc ((3327 : ℝ) / 1000) ((8319 : ℝ) / 2500), fAgent 0 K0 r ((-267 : ℝ) / 1000) < 0 := by
    intro r hr
    unfold fAgent
    have hl1 : (102779177 : ℝ) / 100000000 ≤ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-267 : ℝ) / 1000) / deltaNeg 0) ∧ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-267 : ℝ) / 1000) / deltaNeg 0) ≤ (102779179 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((8319 : ℝ) / 2500) * ((-267 : ℝ) / 1000) / deltaNeg 0) (y := (384297 : ℝ) / 275000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (384297 : ℝ) / 275000) (lo := (20915287 : ℝ) / 62500000) (hi := (66928919 : ℝ) / 200000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-15714787 : ℝ) / 50000000 ≤ Real.log (1 + ((-267 : ℝ) / 1000) / deltaNeg 0) ∧ Real.log (1 + ((-267 : ℝ) / 1000) / deltaNeg 0) ≤ (-31429571 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-267 : ℝ) / 1000) / deltaNeg 0) (y := (241 : ℝ) / 165) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 6 (x := (241 : ℝ) / 165) (lo := (189425729 : ℝ) / 500000000) (hi := (378851461 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlo : (120207099 : ℝ) / 100000000 ≤ Real.log ((3327 : ℝ) / 1000) ∧ Real.log ((3327 : ℝ) / 1000) ≤ (120207101 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := (3327 : ℝ) / 1000) (y := (3327 : ℝ) / 2000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (3327 : ℝ) / 2000) (lo := (101784763 : ℝ) / 200000000) (hi := (254461909 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K0_bounds
    have hL := Lconst_bounds
    have hlogr : Real.log ((3327 : ℝ) / 1000) ≤ Real.log r := Real.log_le_log (by norm_num) hr.1
    have h1le : 1 - 2 * r * ((-267 : ℝ) / 1000) / deltaNeg 0 ≤ 1 - 2 * ((8319 : ℝ) / 2500) * ((-267 : ℝ) / 1000) / deltaNeg 0 := by norm_num [deltaNeg_eq, delta]; nlinarith [hr.2]
    have hl1m : Real.log (1 - 2 * r * ((-267 : ℝ) / 1000) / deltaNeg 0) ≤ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-267 : ℝ) / 1000) / deltaNeg 0) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; nlinarith [hr.1]) h1le
    have hdi : delta 0 = (1 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    nlinarith [hr.2]
  have hf2L : ∀ r ∈ Set.Icc ((3327 : ℝ) / 1000) ((8319 : ℝ) / 2500), 0 < fAgent 2 K2 r ((-597 : ℝ) / 20000) := by
    intro r hr
    unfold fAgent
    have hl1 : (12692951 : ℝ) / 6250000 ≤ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-597 : ℝ) / 20000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-597 : ℝ) / 20000) / deltaNeg 2) ≤ (203087219 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((3327 : ℝ) / 1000) * ((-597 : ℝ) / 20000) / deltaNeg 2) (y := (762073 : ℝ) / 400000) (2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (762073 : ℝ) / 400000) (lo := (644577803 : ℝ) / 1000000000) (hi := (322288903 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-105966349 : ℝ) / 20000000 ≤ Real.log (1 + ((-597 : ℝ) / 20000) / deltaNeg 2) ∧ Real.log (1 + ((-597 : ℝ) / 20000) / deltaNeg 2) ≤ (-66228967 : ℝ) / 12500000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-597 : ℝ) / 20000) / deltaNeg 2) (y := (32 : ℝ) / 25) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (32 : ℝ) / 25) (lo := (61715019 : ℝ) / 250000000) (hi := (246860079 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlo : (30056283 : ℝ) / 25000000 ≤ Real.log ((8319 : ℝ) / 2500) ∧ Real.log ((8319 : ℝ) / 2500) ≤ (60112567 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (8319 : ℝ) / 2500) (y := (8319 : ℝ) / 5000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (8319 : ℝ) / 5000) (lo := (509104141 : ℝ) / 1000000000) (hi := (31819009 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hlogr : Real.log r ≤ Real.log ((8319 : ℝ) / 2500) := Real.log_le_log (by linarith [hr.1]) hr.2
    have h1le : 1 - 2 * ((3327 : ℝ) / 1000) * ((-597 : ℝ) / 20000) / deltaNeg 2 ≤ 1 - 2 * r * ((-597 : ℝ) / 20000) / deltaNeg 2 := by norm_num [deltaNeg_eq, delta]; nlinarith [hr.1]
    have hl1m : Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-597 : ℝ) / 20000) / deltaNeg 2) ≤ Real.log (1 - 2 * r * ((-597 : ℝ) / 20000) / deltaNeg 2) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) h1le
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    nlinarith [hr.1]
  have hf2H : ∀ r ∈ Set.Icc ((3327 : ℝ) / 1000) ((8319 : ℝ) / 2500), fAgent 2 K2 r ((-2983 : ℝ) / 100000) < 0 := by
    intro r hr
    unfold fAgent
    have hl1 : (101522327 : ℝ) / 50000000 ≤ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-2983 : ℝ) / 100000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-2983 : ℝ) / 100000) / deltaNeg 2) ≤ (101522329 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((8319 : ℝ) / 2500) * ((-2983 : ℝ) / 100000) / deltaNeg 2) (y := (9521859 : ℝ) / 5000000) (2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (9521859 : ℝ) / 5000000) (lo := (644152189 : ℝ) / 1000000000) (hi := (5032439 : ℝ) / 7812500) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-517315431 : ℝ) / 100000000 ≤ Real.log (1 + ((-2983 : ℝ) / 100000) / deltaNeg 2) ∧ Real.log (1 + ((-2983 : ℝ) / 100000) / deltaNeg 2) ≤ (-517315421 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-2983 : ℝ) / 100000) / deltaNeg 2) (y := (544 : ℝ) / 375) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 6 (x := (544 : ℝ) / 375) (lo := (372023219 : ℝ) / 1000000000) (hi := (186011611 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlo : (120207099 : ℝ) / 100000000 ≤ Real.log ((3327 : ℝ) / 1000) ∧ Real.log ((3327 : ℝ) / 1000) ≤ (120207101 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := (3327 : ℝ) / 1000) (y := (3327 : ℝ) / 2000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (3327 : ℝ) / 2000) (lo := (101784763 : ℝ) / 200000000) (hi := (254461909 : ℝ) / 500000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hlogr : Real.log ((3327 : ℝ) / 1000) ≤ Real.log r := Real.log_le_log (by norm_num) hr.1
    have h1le : 1 - 2 * r * ((-2983 : ℝ) / 100000) / deltaNeg 2 ≤ 1 - 2 * ((8319 : ℝ) / 2500) * ((-2983 : ℝ) / 100000) / deltaNeg 2 := by norm_num [deltaNeg_eq, delta]; nlinarith [hr.2]
    have hl1m : Real.log (1 - 2 * r * ((-2983 : ℝ) / 100000) / deltaNeg 2) ≤ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-2983 : ℝ) / 100000) / deltaNeg 2) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; nlinarith [hr.1]) h1le
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    nlinarith [hr.2]
  have hf2L_t : ∀ r ∈ Set.Icc ((3327 : ℝ) / 1000) ((8319 : ℝ) / 2500), 0 < fAgent 2 K2 r ((-149203 : ℝ) / 5000000) := by
    intro r hr
    unfold fAgent
    have hl1 : (101529927 : ℝ) / 50000000 ≤ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-149203 : ℝ) / 5000000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-149203 : ℝ) / 5000000) / deltaNeg 2) ≤ (203059857 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((3327 : ℝ) / 1000) * ((-149203 : ℝ) / 5000000) / deltaNeg 2) (y := (190466127 : ℝ) / 100000000) (2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 8 (x := (190466127 : ℝ) / 100000000) (lo := (32215209 : ℝ) / 50000000) (hi := (644304183 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (-261876799 : ℝ) / 50000000 ≤ Real.log (1 + ((-149203 : ℝ) / 5000000) / deltaNeg 2) ∧ Real.log (1 + ((-149203 : ℝ) / 5000000) / deltaNeg 2) ≤ (-130938397 : ℝ) / 25000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-149203 : ℝ) / 5000000) / deltaNeg 2) (y := (12752 : ℝ) / 9375) (-8) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 5 (x := (12752 : ℝ) / 9375) (lo := (307641549 : ℝ) / 1000000000) (hi := (19227597 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hlo : (30056283 : ℝ) / 25000000 ≤ Real.log ((8319 : ℝ) / 2500) ∧ Real.log ((8319 : ℝ) / 2500) ≤ (60112567 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := (8319 : ℝ) / 2500) (y := (8319 : ℝ) / 5000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 7 (x := (8319 : ℝ) / 5000) (lo := (509104141 : ℝ) / 1000000000) (hi := (31819009 : ℝ) / 62500000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hK := K2_bounds
    have hL := Lconst_bounds
    have hlogr : Real.log r ≤ Real.log ((8319 : ℝ) / 2500) := Real.log_le_log (by linarith [hr.1]) hr.2
    have h1le : 1 - 2 * ((3327 : ℝ) / 1000) * ((-149203 : ℝ) / 5000000) / deltaNeg 2 ≤ 1 - 2 * r * ((-149203 : ℝ) / 5000000) / deltaNeg 2 := by norm_num [deltaNeg_eq, delta]; nlinarith [hr.1]
    have hl1m : Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-149203 : ℝ) / 5000000) / deltaNeg 2) ≤ Real.log (1 - 2 * r * ((-149203 : ℝ) / 5000000) / deltaNeg 2) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) h1le
    have hdi : delta 2 = (97 : ℝ) / 100 := by norm_num [delta]
    rw [hdi]
    nlinarith [hr.1]
  have hhL : ∀ S1 ∈ Set.Icc ((29683 : ℝ) / 100000) ((5957 : ℝ) / 20000), hAgent1 S1 ((-7304910653188982439911 : ℝ) / 7378697629483820646400) < 0 := by
    intro S1 hS1
    unfold hAgent1
    have hl1 : (-4712395859 : ℝ) / 100000000 ≤ Real.log (1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) ∧ Real.log (1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) ≤ (-471239579 : ℝ) / 10000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-7304910653188982439911 : ℝ) / 7378697629483820646400) / deltaNeg 1) (y := (100 : ℝ) / 99) (-68) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 2 (x := (100 : ℝ) / 99) (lo := (5025167 : ℝ) / 500000000) (hi := (10050337 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (16656689 : ℝ) / 20000000 ≤ Real.log (1 + (((29683 : ℝ) / 100000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) ∧ Real.log (1 + (((29683 : ℝ) / 100000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) ≤ (10410431 : ℝ) / 12500000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((29683 : ℝ) / 100000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) (y := (700001671822401973429913 : ℝ) / 608742554432415203328000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (700001671822401973429913 : ℝ) / 608742554432415203328000) (lo := (69843639 : ℝ) / 500000000) (hi := (139687281 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hle : 1 + (((29683 : ℝ) / 100000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1 ≤ 1 + (S1 - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1 := by have := div_le_div_of_nonneg_right (by linarith [hS1.1] : ((29683 : ℝ) / 100000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400) ≤ S1 - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) (deltaNeg_pos 1).le; linarith
    have hlm : Real.log (1 + (((29683 : ℝ) / 100000) - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) ≤ Real.log (1 + (S1 - ((-7304910653188982439911 : ℝ) / 7378697629483820646400)) / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]) hle
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith [hS1.1]
  have hhH : ∀ S1 ∈ Set.Icc ((29683 : ℝ) / 100000) ((5957 : ℝ) / 20000), 0 < hAgent1 S1 ((-1826227663297245609959 : ℝ) / 1844674407370955161600) := by
    intro S1 hS1
    unfold hAgent1
    have hl1 : (-4573766421 : ℝ) / 100000000 ≤ Real.log (1 + ((-1826227663297245609959 : ℝ) / 1844674407370955161600) / deltaNeg 1) ∧ Real.log (1 + ((-1826227663297245609959 : ℝ) / 1844674407370955161600) / deltaNeg 1) ≤ (-2286883177 : ℝ) / 50000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + ((-1826227663297245609959 : ℝ) / 1844674407370955161600) / deltaNeg 1) (y := (100 : ℝ) / 99) (-66) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 2 (x := (100 : ℝ) / 99) (lo := (5025167 : ℝ) / 500000000) (hi := (10050337 : ℝ) / 1000000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hl2 : (41664117 : ℝ) / 50000000 ≤ Real.log (1 + (((5957 : ℝ) / 20000) - ((-1826227663297245609959 : ℝ) / 1844674407370955161600)) / deltaNeg 1) ∧ Real.log (1 + (((5957 : ℝ) / 20000) - ((-1826227663297245609959 : ℝ) / 1844674407370955161600)) / deltaNeg 1) ≤ (83328237 : ℝ) / 100000000 := by
      have hfac := log_eq_zpow_two_mul (x := 1 + (((5957 : ℝ) / 20000) - ((-1826227663297245609959 : ℝ) / 1844674407370955161600)) / deltaNeg 1) (y := (35015763323582751790213 : ℝ) / 30437127721620760166400) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
      rw [hfac]
      have hy := log_bounds_of_ge_one 4 (x := (35015763323582751790213 : ℝ) / 30437127721620760166400) (lo := (140135169 : ℝ) / 1000000000) (hi := (35033793 : ℝ) / 250000000) (by norm_num)
        (by norm_num [atanhSum, Finset.sum_range_succ])
        (by norm_num [atanhSum, Finset.sum_range_succ])
      constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
    have hH := H1_bounds
    have hle : 1 + (S1 - ((-1826227663297245609959 : ℝ) / 1844674407370955161600)) / deltaNeg 1 ≤ 1 + (((5957 : ℝ) / 20000) - ((-1826227663297245609959 : ℝ) / 1844674407370955161600)) / deltaNeg 1 := by have := div_le_div_of_nonneg_right (by linarith [hS1.2] : S1 - ((-1826227663297245609959 : ℝ) / 1844674407370955161600) ≤ ((5957 : ℝ) / 20000) - ((-1826227663297245609959 : ℝ) / 1844674407370955161600)) (deltaNeg_pos 1).le; linarith
    have hlm : Real.log (1 + (S1 - ((-1826227663297245609959 : ℝ) / 1844674407370955161600)) / deltaNeg 1) ≤ Real.log (1 + (((5957 : ℝ) / 20000) - ((-1826227663297245609959 : ℝ) / 1844674407370955161600)) / deltaNeg 1) := Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith [hS1.1]) hle
    have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
    rw [hd1]
    linarith [hS1.2]
  -- Crucial feasibility lemma: on [a3, b3], u0(r) + u2(r) > -0.99 / r
  have hc10_feas_3 : ∀ r ∈ Set.Icc ((3327 : ℝ) / 1000) ((8319 : ℝ) / 2500), ∀ u0 u2,
      u0 ∈ Set.Ioo ((-67 : ℝ) / 250) ((-267 : ℝ) / 1000) → u2 ∈ Set.Ioo ((-597 : ℝ) / 20000) ((-2983 : ℝ) / 100000) →
      fAgent 0 K0 r u0 = 0 → fAgent 2 K2 r u2 = 0 →
      -deltaNeg 1 < -r * (-(u0 + u2)) := by
    intro r hr u0 u2 h0m h2m hf0 hf2
    have hr_pos : 0 < r := by linarith [hr.1]
    have ha2 : StrictAntiOn (fAgent 2 K2 r) (Set.Icc ((-597 : ℝ) / 20000) ((-2983 : ℝ) / 100000)) :=
      fAgent_strictAntiOn 2 K2 hr_pos (by norm_num [deltaNeg_eq, delta])
        (by linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 2 * r) (by norm_num : ((-2983 : ℝ) / 100000) < 0), deltaNeg_pos 2])
    have hu2_gt : (-149203 : ℝ) / 5000000 < u2 := by
      have hp := hf2L_t r hr
      by_contra hle; push Not at hle
      have := ha2.antitoneOn ⟨le_of_lt h2m.1, le_of_lt h2m.2⟩ ⟨by norm_num, by norm_num⟩ hle
      linarith
    let ucrit : ℝ := -(99/100) / r - ((-149203 : ℝ) / 5000000)
    have hucrit_le : ucrit ≤ (-3711260081 : ℝ) / 13865000000 := by
      dsimp [ucrit]
      have hdiv : (99/100 : ℝ) / ((8319 : ℝ) / 2500) ≤ (99/100) / r :=
        div_le_div_of_nonneg_left (by norm_num) hr_pos hr.2
      rw [neg_div]; linarith
    have hucrit_ge : ((-67 : ℝ) / 250) ≤ ucrit := by
      dsimp [ucrit]
      have hdiv : (99/100 : ℝ) / r ≤ (99/100) / ((3327 : ℝ) / 1000) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr.1
      have hnum : -((67 : ℝ) / 250) ≤ -((99/100 : ℝ) / ((3327 : ℝ) / 1000)) - ((-149203 : ℝ) / 5000000) := by
        norm_num
      rw [neg_div, neg_div]; linarith
    have hucrit_pos_f : 0 < fAgent 0 K0 r ucrit := by
      unfold fAgent
      have h2ruc : -2 * r * ucrit = 198/100 + 2 * r * ((-149203 : ℝ) / 5000000) := by
        dsimp [ucrit]; field_simp [hr_pos.ne']; ring
      have h2ruc_ge : 198/100 + 2 * ((8319 : ℝ) / 2500) * ((-149203 : ℝ) / 5000000) ≤ -2 * r * ucrit := by
        rw [h2ruc]; nlinarith [hr.2]
      have harg1_eq : 1 - 2 * r * ucrit / deltaNeg 0 = 1 + (-2 * r * ucrit) / deltaNeg 0 := by ring
      have hl1m : Real.log (1 + (198/100 + 2 * ((8319 : ℝ) / 2500) * ((-149203 : ℝ) / 5000000)) / deltaNeg 0) ≤
          Real.log (1 - 2 * r * ucrit / deltaNeg 0) := by
        rw [harg1_eq]
        exact Real.log_le_log (by norm_num [deltaNeg_eq, delta])
          (by have := div_le_div_of_nonneg_right h2ruc_ge (deltaNeg_pos 0).le; linarith)
      have hl2m : Real.log (1 + ucrit / deltaNeg 0) ≤ Real.log (1 + ((-3711260081 : ℝ) / 13865000000) / deltaNeg 0) :=
        Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith)
          (by have := div_le_div_of_nonneg_right hucrit_le (deltaNeg_pos 0).le; linarith)
      have hlogr : Real.log r ≤ Real.log ((8319 : ℝ) / 2500) := Real.log_le_log hr_pos hr.2
      have hl1 : (25735117 : ℝ) / 25000000 ≤ Real.log (1 + (198/100 + 2 * ((8319 : ℝ) / 2500) * ((-149203 : ℝ) / 5000000)) / deltaNeg 0) ∧ Real.log (1 + (198/100 + 2 * ((8319 : ℝ) / 2500) * ((-149203 : ℝ) / 5000000)) / deltaNeg 0) ≤ (10294047 : ℝ) / 10000000 := by
        have hfac := log_eq_zpow_two_mul (x := 1 + (198/100 + 2 * ((8319 : ℝ) / 2500) * ((-149203 : ℝ) / 5000000)) / deltaNeg 0) (y := (5773760081 : ℝ) / 4125000000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
        rw [hfac]
        have hy := log_bounds_of_ge_one 5 (x := (5773760081 : ℝ) / 4125000000) (lo := (336257507 : ℝ) / 1000000000) (hi := (33625751 : ℝ) / 100000000) (by norm_num)
          (by norm_num [atanhSum, Finset.sum_range_succ])
          (by norm_num [atanhSum, Finset.sum_range_succ])
        constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
      have hl2 : (-31522441 : ℝ) / 100000000 ≤ Real.log (1 + ((-3711260081 : ℝ) / 13865000000) / deltaNeg 0) ∧ Real.log (1 + ((-3711260081 : ℝ) / 13865000000) / deltaNeg 0) ≤ (-31522439 : ℝ) / 100000000 := by
        have hfac := log_eq_zpow_two_mul (x := 1 + ((-3711260081 : ℝ) / 13865000000) / deltaNeg 0) (y := (10015089919 : ℝ) / 6863175000) (-1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
        rw [hfac]
        have hy := log_bounds_of_ge_one 6 (x := (10015089919 : ℝ) / 6863175000) (lo := (377922783 : ℝ) / 1000000000) (hi := (188961393 : ℝ) / 500000000) (by norm_num)
          (by norm_num [atanhSum, Finset.sum_range_succ])
          (by norm_num [atanhSum, Finset.sum_range_succ])
        constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
      have hlr : (30056283 : ℝ) / 25000000 ≤ Real.log ((8319 : ℝ) / 2500) ∧ Real.log ((8319 : ℝ) / 2500) ≤ (60112567 : ℝ) / 50000000 := by
        have hfac := log_eq_zpow_two_mul (x := (8319 : ℝ) / 2500) (y := (8319 : ℝ) / 5000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
        rw [hfac]
        have hy := log_bounds_of_ge_one 7 (x := (8319 : ℝ) / 5000) (lo := (509104141 : ℝ) / 1000000000) (hi := (31819009 : ℝ) / 62500000) (by norm_num)
          (by norm_num [atanhSum, Finset.sum_range_succ])
          (by norm_num [atanhSum, Finset.sum_range_succ])
        constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
      have hK0 := K0_bounds
      have hL := Lconst_bounds
      have hd0 : delta 0 = 1 / 100 := by norm_num [delta]
      rw [hd0]
      linarith
    have ha0 : StrictAntiOn (fAgent 0 K0 r) (Set.Icc ((-67 : ℝ) / 250) ((-267 : ℝ) / 1000)) :=
      fAgent_strictAntiOn 0 K0 hr_pos (by norm_num [deltaNeg_eq, delta])
        (by linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 2 * r) (by norm_num : ((-267 : ℝ) / 1000) < 0), deltaNeg_pos 0])
    have hu0_gt : ucrit < u0 := by
      by_contra hle; push Not at hle
      have := ha0.antitoneOn ⟨le_of_lt h0m.1, le_of_lt h0m.2⟩ ⟨hucrit_ge, by linarith⟩ hle
      linarith
    have hsum : -(99/100) / r < u0 + u2 := by dsimp [ucrit] at hu0_gt; linarith
    have hmul : -(99/100) < r * (u0 + u2) := by
      have := mul_lt_mul_of_pos_left hsum hr_pos
      have heq : r * (-(99/100) / r) = -(99/100) := by field_simp [hr_pos.ne']
      linarith
    norm_num [deltaNeg_eq, delta]
    linarith [hmul]
  obtain ⟨r, u0, u2, v, hr, h0m, h2m, hvm, hf0_z, hf2_z, z, hNash, hz0⟩ := exists_nashEq_on_bracket'
    (a := (3327 : ℝ) / 1000) (b := (8319 : ℝ) / 2500)
    (u0L := (-67 : ℝ) / 250) (u0H := (-267 : ℝ) / 1000)
    (u2L := (-597 : ℝ) / 20000) (u2H := (-2983 : ℝ) / 100000)
    (vL := (-7304910653188982439911 : ℝ) / 7378697629483820646400) (vH := (-1826227663297245609959 : ℝ) / 1844674407370955161600)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta]) (by norm_num)
    (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta]) (by norm_num)
    (by norm_num [deltaNeg_eq, delta]) (by norm_num [deltaNeg_eq, delta])
    hf0L hf0H hf2L hf2H hc10_feas_3
    (fun S1 hS1 => hhL S1 ⟨by linarith [hS1.1], by linarith [hS1.2]⟩)
    (fun S1 hS1 => hhH S1 ⟨by linarith [hS1.1], by linarith [hS1.2]⟩)
    (fun u0 u2 v h0m h2m hvm hf0 hf2 hh => g_pos_at_a3 u0 u2 v h0m h2m hvm hf0 hf2 hh)
    (fun u0 u2 v h0m h2m hvm hf0 hf2 hh => g_neg_at_b3 u0 u2 v h0m h2m hvm hf0 hf2 hh)
  refine ⟨z, hNash, ?_⟩
  rw [hz0]
  have hCs00 : Cstar 0 0 ≤ (133798 : ℝ) / 100000 := by
    unfold Cstar; rw [ybar1_0_eq, y1_00_eq, y1_10_eq, y1_20_eq]
    have h1 := log_two_bounds; have h2 := log_10000_8499_bounds; have h6 := log_4150_2833_bounds
    norm_num [C1, delta]; linarith
  have hc00_ge : -2 * ((3327 : ℝ) / 1000) * ((-267 : ℝ) / 1000) ≤ -2 * r * u0 := by
    have : ((3327 : ℝ) / 1000) * (-((-267 : ℝ) / 1000)) ≤ r * (-u0) :=
      mul_le_mul hr.1 (by linarith [h0m.2]) (by norm_num) (by linarith [hr.1])
    linarith
  have hc10_le : -r * (-(u0 + u2)) ≤ -((3327 : ℝ) / 1000) * ((29683 : ℝ) / 100000) := by
    have : ((3327 : ℝ) / 1000) * ((29683 : ℝ) / 100000) ≤ r * (-(u0 + u2)) :=
      mul_le_mul hr.1 (by linarith [h0m.2, h2m.2]) (by norm_num) (by linarith [hr.1])
    linarith
  have hc20_le : -2 * r * u2 ≤ -2 * ((8319 : ℝ) / 2500) * ((-597 : ℝ) / 20000) := by
    have : r * (-u2) ≤ ((8319 : ℝ) / 2500) * (-((-597 : ℝ) / 20000)) :=
      mul_le_mul hr.2 (by linarith [h2m.1]) (by linarith [h2m.2]) (by linarith [hr.1])
    linarith
  have hy00_ge : Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-267 : ℝ) / 1000) / deltaNeg 0) ≤ Real.log (1 - 2 * r * u0 / deltaNeg 0) :=
    Real.log_le_log (by norm_num [deltaNeg_eq, delta])
      (by have := div_le_div_of_nonneg_right hc00_ge (deltaNeg_pos 0).le
          have heq1 : 1 - 2 * ((3327 : ℝ) / 1000) * ((-267 : ℝ) / 1000) / deltaNeg 0 = 1 + (-2 * ((3327 : ℝ) / 1000) * ((-267 : ℝ) / 1000)) / deltaNeg 0 := by ring
          have heq2 : 1 - 2 * r * u0 / deltaNeg 0 = 1 + (-2 * r * u0) / deltaNeg 0 := by ring
          rw [heq1, heq2]; linarith)
  have hy10_le : Real.log (1 + (-r * (-(u0 + u2))) / deltaNeg 1) ≤ Real.log (1 + (-((3327 : ℝ) / 1000) * ((29683 : ℝ) / 100000)) / deltaNeg 1) :=
    Real.log_le_log (by
        have h := hc10_feas_3 r hr u0 u2 h0m h2m hf0_z hf2_z
        have hdiv : -1 < (-r * (-(u0 + u2))) / deltaNeg 1 := by
          rw [lt_div_iff₀ (deltaNeg_pos 1)]; linarith
        linarith)
      (by have := div_le_div_of_nonneg_right hc10_le (deltaNeg_pos 1).le; linarith)
  have hy20_le : Real.log (1 - 2 * r * u2 / deltaNeg 2) ≤ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-597 : ℝ) / 20000) / deltaNeg 2) :=
    Real.log_le_log (by norm_num [deltaNeg_eq, delta]; linarith [mul_neg_of_pos_of_neg (by linarith [hr.1] : 0 < 2 * r) (by linarith [h2m.2] : u2 < 0)])
      (by have := div_le_div_of_nonneg_right hc20_le (deltaNeg_pos 2).le
          have heq1 : 1 - 2 * r * u2 / deltaNeg 2 = 1 + (-2 * r * u2) / deltaNeg 2 := by ring
          have heq2 : 1 - 2 * ((8319 : ℝ) / 2500) * ((-597 : ℝ) / 20000) / deltaNeg 2 = 1 + (-2 * ((8319 : ℝ) / 2500) * ((-597 : ℝ) / 20000)) / deltaNeg 2 := by ring
          rw [heq1, heq2]; linarith)
  have hy00_v : (41107 : ℝ) / 40000 ≤ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-267 : ℝ) / 1000) / deltaNeg 0) ∧ Real.log (1 - 2 * ((3327 : ℝ) / 1000) * ((-267 : ℝ) / 1000) / deltaNeg 0) ≤ (256919 : ℝ) / 250000 := by
    have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((3327 : ℝ) / 1000) * ((-267 : ℝ) / 1000) / deltaNeg 0) (y := (153701 : ℝ) / 110000) (1) (by norm_num) (by norm_num [deltaNeg_eq, delta])
    rw [hfac]
    have hy := log_bounds_of_ge_one 5 (x := (153701 : ℝ) / 110000) (lo := (334528789 : ℝ) / 1000000000) (hi := (41816099 : ℝ) / 125000000) (by norm_num)
      (by norm_num [atanhSum, Finset.sum_range_succ])
      (by norm_num [atanhSum, Finset.sum_range_succ])
    constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
  have hy10_v : (-600301 : ℝ) / 100000 ≤ Real.log (1 + (-((3327 : ℝ) / 1000) * ((29683 : ℝ) / 100000)) / deltaNeg 1) ∧ Real.log (1 + (-((3327 : ℝ) / 1000) * ((29683 : ℝ) / 100000)) / deltaNeg 1) ≤ (-6003009 : ℝ) / 1000000 := by
    have hfac := log_eq_zpow_two_mul (x := 1 + (-((3327 : ℝ) / 1000) * ((29683 : ℝ) / 100000)) / deltaNeg 1) (y := (652424 : ℝ) / 515625) (-9) (by norm_num) (by norm_num [deltaNeg_eq, delta])
    rw [hfac]
    have hy := log_bounds_of_ge_one 4 (x := (652424 : ℝ) / 515625) (lo := (235314899 : ℝ) / 1000000000) (hi := (117657451 : ℝ) / 500000000) (by norm_num)
      (by norm_num [atanhSum, Finset.sum_range_succ])
      (by norm_num [atanhSum, Finset.sum_range_succ])
    constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
  have hy20_v : (507757 : ℝ) / 250000 ≤ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-597 : ℝ) / 20000) / deltaNeg 2) ∧ Real.log (1 - 2 * ((8319 : ℝ) / 2500) * ((-597 : ℝ) / 20000) / deltaNeg 2) ≤ (2031029 : ℝ) / 1000000 := by
    have hfac := log_eq_zpow_two_mul (x := 1 - 2 * ((8319 : ℝ) / 2500) * ((-597 : ℝ) / 20000) / deltaNeg 2) (y := (1905481 : ℝ) / 1000000) (2) (by norm_num) (by norm_num [deltaNeg_eq, delta])
    rw [hfac]
    have hy := log_bounds_of_ge_one 8 (x := (1905481 : ℝ) / 1000000) (lo := (644734469 : ℝ) / 1000000000) (hi := (80591809 : ℝ) / 125000000) (by norm_num)
      (by norm_num [atanhSum, Finset.sum_range_succ])
      (by norm_num [atanhSum, Finset.sum_range_succ])
    constructor <;> norm_num <;> linarith [log_two_bounds.1, log_two_bounds.2, hy.1, hy.2]
  have hd0 : delta 0 = 1 / 100 := by norm_num [delta]
  have hd1 : delta 1 = 1 / 100 := by norm_num [delta]
  have hd2 : delta 2 = 97 / 100 := by norm_num [delta]
  rw [hd0, hd1, hd2]
  linarith

/-! ## Part 8: Headline Non-Uniqueness Theorem -/

/-- **Main Theorem (Disproof of Uniqueness for Anthropelos & Kardaras 2017, n = 4, |Ω| = 3):**
    The explicit, exact rational, ℤ₂-symmetric 4-agent, 3-state CARA risk-sharing game
    `(delta, Cstar, Qstar)` possesses at least three pairwise distinct Nash equilibria
    `z1, z2, z3 ∈ Δ₄` satisfying every condition of Propositions 3.5–3.6 verbatim. -/
theorem ak_4agent_3state_nonuniqueness :
    ∃ z1 z2 z3 : Fin 4 → ℝ,
      z1 ≠ z2 ∧ z2 ≠ z3 ∧ z1 ≠ z3 ∧
      IsNashEq z1 ∧ IsNashEq z2 ∧ IsNashEq z3 := by
  obtain ⟨z2, hN2, hz2_neg⟩ := exists_nashEq_z2
  obtain ⟨z3, hN3, hz3_pos⟩ := exists_nashEq_z3
  refine ⟨0, z2, z3, ?_, ?_, ?_, isNashEq_z1, hN2, hN3⟩
  · intro h; have := congrFun h 0; simp at this; linarith
  · intro h; have := congrFun h 0; linarith
  · intro h; have := congrFun h 0; simp at this; linarith

end AKDisproofFull
