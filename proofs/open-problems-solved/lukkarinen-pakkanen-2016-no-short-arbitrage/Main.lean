import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
  Main.lean
  Lean 4.36 + Mathlib formalization of the full continuous-time `S : ℝ → ℝ`
  telescoping counterexample (`r_k = 2 / k`) and the discrete multiplicative
  no-borrowing / no-short-selling bound for Lukkarinen & Pakkanen (2016),
  Open Question 2.14.

  Contents:
  - Part 1: Exact rational telescoping identities (`ℚ`, `Finset.range N`).
  - Part 2: Discrete multiplicative no-borrow / no-short bound.
  - Part 3: Critical case (`r_k = 1 / k`) algebraic recurrence.
  - Part 4: Full continuous-time counterexample on `[0, 1]` over `ℝ`:
      * `tPt k = 1 / (2k - 1)`, `sPt k = 1 / (2k)` (`k ≥ 1`),
      * `CR k = 2 / (k * (k + 1))`, `a k = CR (k + 1)`,
      * piecewise-linear `S : ℝ → ℝ` with `S 0 = 1`, `S (sPt k) = 1`, `S (tPt k) = 1 + 2/k`,
      * `phi : ℝ → ℝ` equal to `a k` on `[sPt k, tPt k)` and `0` elsewhere,
      * `psi : ℝ → ℝ` equal to `0` on `[sPt k, tPt k)`, `CR (k + 1)` on `[tPt (k+1), sPt k)`,
        `0` at `0`, `1` at `1`, with `V t = phi t * S t + psi t`,
      * continuity `ContinuousOn S (Set.Icc 0 1)` (incl. right-continuity at `0`),
      * strict positivity `∀ t ∈ Set.Icc 0 1, 1 ≤ S t`,
      * admissibility `∀ t, 0 ≤ phi t` and `∀ t ∈ Set.Icc 0 1, 0 ≤ psi t`,
      * exact total variation `HasSum (fun k => 2 * a (k + 1)) 2` and
        `eVariationOn phi (Set.Icc 0 1) = 2`,
      * `V 0 = 0`, `V 1 = 1`, `Tendsto (fun N => CR (N + 1)) atTop (nhds 0)`, and
        `HasSum (fun k => a (k + 1) * (S (tPt (k + 1)) - S (sPt (k + 1)))) 1`,
      * proper Riemann–Stieltjes integral via tagged partitions and integration by parts:
        `∀ t ∈ Set.Icc 0 1, HasRiemannStieltjesIntegral phi S 0 t (V t)`,
      * bonus: `Summable` for `(2 / (k + 1))^2` and `(2 / (k + 1))^p` (`p > 1`).
-/

namespace LukkarinenPakkanen2016

open BigOperators Finset Filter Topology

/-! ## Part 1: Exact Rational Telescoping Counterexample (`r_k = 2 / k`) -/

/-- Cash balance at the end of cycle `k` (`k ≥ 1`): `C(k) = 2 / (k (k + 1))`. -/
def C (k : ℕ) : ℚ :=
  (2 : ℚ) / ((k : ℚ) * ((k : ℚ) + 1))

/-- Low price on cycle `k`: `S(s_k) = 1`. -/
def S_low : ℚ := 1

/-- High price on cycle `k`: `S(t_k) = 1 + 2 / k`. -/
def S_high (k : ℕ) : ℚ :=
  1 + (2 : ℚ) / (k : ℚ)

/-- Share purchase size on cycle `k`: `a_k = C(k + 1) / S(s_k) = C(k + 1)`. -/
def shares (k : ℕ) : ℚ := C (k + 1)

lemma C_pos {k : ℕ} (hk : 1 ≤ k) : 0 < C k := by
  unfold C
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  positivity

lemma C_one : C 1 = 1 := by
  unfold C
  norm_num

lemma shares_pos (k : ℕ) : 0 < shares k := by
  unfold shares
  exact C_pos (Nat.succ_pos k)

/-- Exact zero-cash check immediately after buying `shares k` at `S_low = 1`. -/
lemma buy_cash_nonneg (k : ℕ) : C (k + 1) - shares k * S_low = 0 := by
  unfold shares S_low
  ring

/-- Exact telescoping step identity: buying `C(k+1)` at `1` and selling at `1 + 2/k` yields `C(k)`. -/
lemma telescoping_step {k : ℕ} (hk : 1 ≤ k) :
    shares k * S_high k = C k := by
  unfold shares S_high C
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℚ) + 1 + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hk0, hk1, hk2]
  ring

/-- Exact cycle profit telescoping identity: `a_k (S(t_k) - S(s_k)) = C(k) - C(k + 1)`. -/
lemma cycle_profit {k : ℕ} (hk : 1 ≤ k) :
    shares k * (S_high k - S_low) = C k - C (k + 1) := by
  calc
    shares k * (S_high k - S_low)
        = shares k * S_high k - shares k * S_low := by ring
    _ = C k - C (k + 1) := by
        rw [telescoping_step hk]
        unfold shares S_low
        ring

/-- Partial-fraction identity for `C(k)`: `C(k) = 2/k - 2/(k+1)`. -/
lemma C_partial_fraction {k : ℕ} (hk : 1 ≤ k) :
    C k = (2 : ℚ) / (k : ℚ) - (2 : ℚ) / ((k : ℚ) + 1) := by
  unfold C
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hk0, hk1]
  ring

/-- Cumulative profit over cycles `k = 1, ..., N` telescopes to `1 - C(N + 1)`. -/
theorem total_profit_telescopes (N : ℕ) :
    (∑ k ∈ Finset.range N, shares (k + 1) * (S_high (k + 1) - S_low))
      = 1 - C (N + 1) := by
  induction N with
  | zero =>
      simp [C_one]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, cycle_profit (Nat.succ_pos n)]
      ring

/-- Exact round-trip turnover of `φ` on the first `N` cycles:
    `∑_{k=1}^N 2 * shares k = 2 * (1 - 2 / (N + 2))`. -/
theorem total_turnover_telescopes (N : ℕ) :
    (∑ k ∈ Finset.range N, (2 : ℚ) * shares (k + 1))
      = (2 : ℚ) * (1 - (2 : ℚ) / ((N : ℚ) + 2)) := by
  induction N with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold shares
      rw [C_partial_fraction (by omega : 1 ≤ n + 2)]
      push_cast
      have h1 : (n : ℚ) + 2 ≠ 0 := by positivity
      have h2 : (n : ℚ) + 3 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring

/-- Uniform turnover bound: for every truncation `N`, `TV(φ_N) < 2`. -/
theorem total_turnover_lt_two (N : ℕ) :
    (∑ k ∈ Finset.range N, (2 : ℚ) * shares (k + 1)) < 2 := by
  rw [total_turnover_telescopes N]
  have hpos : (0 : ℚ) < (2 : ℚ) / ((N : ℚ) + 2) := by positivity
  linarith

/-- Starting with seed `C(N + 1)` before cycle `N`, the final wealth after cycle `1` is exactly `1`. -/
theorem final_wealth_eq_one (N : ℕ) :
    C (N + 1) + (∑ k ∈ Finset.range N, shares (k + 1) * (S_high (k + 1) - S_low)) = 1 := by
  rw [total_profit_telescopes N]
  ring


/-! ## Part 2: Discrete Multiplicative No-Borrow / No-Short Bound -/

/-- Single-step no-borrow / no-short multiplicative bound. -/
theorem discrete_step_bound
    {V S_curr S_next phi : ℚ}
    (hS : 0 < S_curr)
    (hphi_lo : 0 ≤ phi)
    (hphi_hi : phi * S_curr ≤ V) :
    V + phi * (S_next - S_curr) ≤ V * max (1 : ℚ) (S_next / S_curr) := by
  have hV_nonneg : 0 ≤ V := by
    have : 0 ≤ phi * S_curr := mul_nonneg hphi_lo (le_of_lt hS)
    linarith
  by_cases hup : S_curr ≤ S_next
  · have hmax : max (1 : ℚ) (S_next / S_curr) = S_next / S_curr := by
      apply max_eq_right
      exact (one_le_div hS).mpr hup
    rw [hmax]
    have hdiff : 0 ≤ S_next - S_curr := sub_nonneg.mpr hup
    have hmul : phi * (S_next - S_curr) ≤ (V / S_curr) * (S_next - S_curr) := by
      apply mul_le_mul_of_nonneg_right _ hdiff
      exact (le_div_iff₀ hS).mpr hphi_hi
    have hsimp : V + (V / S_curr) * (S_next - S_curr) = V * (S_next / S_curr) := by
      have hS0 : S_curr ≠ 0 := ne_of_gt hS
      field_simp [hS0]
      ring
    linarith
  · push Not at hup
    have hmax : max (1 : ℚ) (S_next / S_curr) = 1 := by
      apply max_eq_left
      exact (div_le_one hS).mpr (le_of_lt hup)
    rw [hmax, mul_one]
    have hneg : phi * (S_next - S_curr) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hphi_lo (sub_nonpos.mpr (le_of_lt hup))
    linarith

/-- Discrete zero-seed triviality: starting with `V_0 = 0`, no positive wealth is reachable. -/
theorem discrete_zero_seed_trivial
    {S_curr S_next phi : ℚ}
    (hS : 0 < S_curr)
    (hphi_lo : 0 ≤ phi)
    (hphi_hi : phi * S_curr ≤ 0) :
    phi = 0 ∧ (0 : ℚ) + phi * (S_next - S_curr) = 0 := by
  have hle : phi ≤ 0 := by nlinarith
  have hphi0 : phi = 0 := le_antisymm hle hphi_lo
  exact ⟨hphi0, by simp [hphi0]⟩


/-! ## Part 3: Critical Case (`r_k = 1 / k`) Algebraic Recurrence -/

def C_crit (k : ℕ) : ℚ := (1 : ℚ) / (k : ℚ)

lemma crit_step {k : ℕ} (hk : 1 ≤ k) :
    C_crit (k + 1) * (1 + (1 : ℚ) / (k : ℚ)) = C_crit k := by
  unfold C_crit
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hk0, hk1]


/-! ## Part 4: Full Continuous-Time Counterexample on `[0, 1]` over `ℝ` -/

/-- Upper node of cycle `k` (`k ≥ 1`): `tPt k = 1 / (2k - 1)`. -/
noncomputable def tPt (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) - 1)

/-- Lower node of cycle `k` (`k ≥ 1`): `sPt k = 1 / (2k)`. -/
noncomputable def sPt (k : ℕ) : ℝ := 1 / (2 * (k : ℝ))

/-- Cash sequence over `ℝ`: `CR k = 2 / (k * (k + 1))`. -/
noncomputable def CR (k : ℕ) : ℝ := 2 / ((k : ℝ) * ((k : ℝ) + 1))

/-- Share size on cycle `k`: `a k = CR (k + 1)`. -/
noncomputable def a (k : ℕ) : ℝ := CR (k + 1)

/-- For `x ∈ (0, 1)`, `idx x = ⌈1/x⌉₊ - 1 ≥ 1` satisfies `1 / (idx x + 1) ≤ x < 1 / idx x`. -/
noncomputable def idx (x : ℝ) : ℕ := Nat.ceil (1 / x) - 1

/-- Piecewise-linear continuous price process `S : ℝ → ℝ` with `S 0 = 1`, `S (sPt k) = 1`,
    `S (tPt k) = 1 + 2 / k` (`k ≥ 1`), extended constantly by `1` on `(-∞, 0]` and `3` on `[1, ∞)`. -/
noncomputable def S (x : ℝ) : ℝ :=
  if x ≤ 0 then 1
  else if 1 ≤ x then 3
  else
    let n := idx x
    if n % 2 = 1 then
      let k := (n + 1) / 2
      1 + (2 / (k : ℝ)) * ((x - sPt k) / (tPt k - sPt k))
    else
      let k := n / 2
      1 + (2 / ((k : ℝ) + 1)) * ((sPt k - x) / (sPt k - tPt (k + 1)))

/-- Trading strategy `phi : ℝ → ℝ`, equal to `a k` on `[sPt k, tPt k)` (`k ≥ 1`) and `0` elsewhere. -/
noncomputable def phi (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 0
  else
    let n := idx x
    if n % 2 = 1 then a ((n + 1) / 2) else 0

/-- Cash holding `psi : ℝ → ℝ`: `0` on `[sPt k, tPt k)`, `CR (k + 1)` on `[tPt (k + 1), sPt k)`,
    `0` at `0`, and `1` at `1`. -/
noncomputable def psi (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else
    let n := idx x
    if n % 2 = 1 then 0 else CR (n / 2 + 1)

/-- Portfolio wealth process `V t = phi t * S t + psi t`. -/
noncomputable def V (x : ℝ) : ℝ := phi x * S x + psi x

/-! ### Node ordering and `idx` characterization -/

lemma tPt_one : tPt 1 = 1 := by unfold tPt; norm_num

lemma sPt_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sPt k := by
  unfold sPt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

lemma tPt_pos {k : ℕ} (hk : 1 ≤ k) : 0 < tPt k := by
  unfold tPt
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < 2 * (k : ℝ) - 1 := by linarith
  positivity

lemma sPt_lt_tPt {k : ℕ} (hk : 1 ≤ k) : sPt k < tPt k := by
  unfold sPt tPt
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  apply one_div_lt_one_div_of_lt
  · linarith
  · linarith

lemma tPt_succ_lt_sPt {k : ℕ} (hk : 1 ≤ k) : tPt (k + 1) < sPt k := by
  unfold tPt sPt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  push_cast
  apply one_div_lt_one_div_of_lt
  · positivity
  · linarith

lemma tPt_le_one {k : ℕ} (hk : 1 ≤ k) : tPt k ≤ 1 := by
  unfold tPt
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_one (by linarith)]
  linarith

lemma sPt_lt_one {k : ℕ} (hk : 1 ≤ k) : sPt k < 1 :=
  lt_of_lt_of_le (sPt_lt_tPt hk) (tPt_le_one hk)

lemma tPt_succ_lt_one {k : ℕ} (hk : 1 ≤ k) : tPt (k + 1) < 1 :=
  lt_of_lt_of_le (tPt_succ_lt_sPt hk) (le_of_lt (sPt_lt_one hk))

lemma tPt_strictAnti {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) : tPt k < tPt j := by
  unfold tPt
  have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjk_r : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
  apply one_div_lt_one_div_of_lt (by linarith) (by linarith)

lemma sPt_strictAnti {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) : sPt k < sPt j := by
  unfold sPt
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hjk_r : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
  apply one_div_lt_one_div_of_lt (by linarith) (by linarith)

lemma tPt_le_of_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : tPt k ≤ tPt j := by
  rcases hjk.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (tPt_strictAnti hj hlt)

lemma sPt_le_of_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : sPt k ≤ sPt j := by
  rcases hjk.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (sPt_strictAnti hj hlt)

lemma idx_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 ≤ idx x ∧ 1 / ((idx x : ℝ) + 1) ≤ x ∧ x < 1 / (idx x : ℝ) := by
  have hinv_gt : 1 < 1 / x := (one_lt_div hx0).mpr hx1
  have hceil_gt : 1 < Nat.ceil (1 / x) := by
    by_contra h
    push Not at h
    have hle : 1 / x ≤ 1 := le_trans (Nat.le_ceil (1 / x)) (by exact_mod_cast h)
    linarith
  have hidx_pos : 1 ≤ idx x := by unfold idx; omega
  have hidx_succ : idx x + 1 = Nat.ceil (1 / x) := by unfold idx; omega
  have hidx_lt_ceil : idx x < Nat.ceil (1 / x) := by omega
  have hidx_lt_inv : (idx x : ℝ) < 1 / x := by
    by_contra h
    push Not at h
    have := Nat.ceil_le.mpr h
    omega
  have hinv_le_succ : 1 / x ≤ (idx x : ℝ) + 1 := by
    have : 1 / x ≤ (Nat.ceil (1 / x) : ℝ) := Nat.le_ceil _
    rw [← hidx_succ] at this
    exact_mod_cast this
  have hidx_rpos : (0 : ℝ) < (idx x : ℝ) := by exact_mod_cast hidx_pos
  refine ⟨hidx_pos, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hx0).mp hinv_le_succ
    linarith
  · rw [lt_div_iff₀ hidx_rpos]
    have := (lt_div_iff₀ hx0).mp hidx_lt_inv
    linarith

lemma idx_eq_of_bounds {x : ℝ} {n : ℕ} (hx0 : 0 < x) (hn : 1 ≤ n)
    (h1 : 1 / ((n : ℝ) + 1) ≤ x) (h2 : x < 1 / (n : ℝ)) :
    idx x = n := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv_le : 1 / x ≤ ((n + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hx0]
    push_cast
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp h1
    linarith
  have hlt_inv : (n : ℝ) < 1 / x := by
    rw [lt_div_iff₀ hx0]
    have := (lt_div_iff₀ hn_rpos).mp h2
    linarith
  have hceil_le : Nat.ceil (1 / x) ≤ n + 1 := Nat.ceil_le.mpr hinv_le
  have hlt_ceil : n < Nat.ceil (1 / x) := by
    by_contra h
    push Not at h
    have : 1 / x ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h)
    linarith
  have hceil_eq : Nat.ceil (1 / x) = n + 1 := by omega
  unfold idx
  omega

lemma idx_on_up {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx1 : sPt k ≤ x) (hx2 : x < tPt k) :
    idx x = 2 * k - 1 := by
  have hx0 : 0 < x := lt_of_lt_of_le (sPt_pos hk) hx1
  apply idx_eq_of_bounds hx0 (by omega)
  · have hcast : ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by
      have : 2 * k - 1 + 1 = 2 * k := by omega
      exact_mod_cast this
    rw [hcast]
    exact hx1
  · have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      push_cast; ring
    rw [hcast]
    exact hx2

lemma idx_on_down {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx1 : tPt (k + 1) ≤ x) (hx2 : x < sPt k) :
    idx x = 2 * k := by
  have hx0 : 0 < x := lt_of_lt_of_le (tPt_pos (by omega)) hx1
  apply idx_eq_of_bounds hx0 (by omega)
  · have hcast : ((2 * k : ℕ) : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
      push_cast; ring
    rw [hcast]
    exact hx1
  · push_cast
    exact hx2

lemma tPt_tendsto_zero : Tendsto tPt atTop (nhds 0) := by
  have h1 : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [Real.norm_of_nonneg (le_of_lt (tPt_pos hk))]
  unfold tPt
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  apply one_div_le_one_div_of_le (by linarith) (by linarith)

lemma exists_tPt_le {x : ℝ} (hx : 0 < x) : ∃ N : ℕ, 1 ≤ N ∧ tPt (N + 1) ≤ x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
  refine ⟨N + 1, by omega, ?_⟩
  unfold tPt
  have hden : 0 < 2 * ((N + 1 + 1 : ℕ) : ℝ) - 1 := by
    push_cast; linarith
  rw [div_le_iff₀ hden]
  have h1 : 1 < (N : ℝ) * x := (div_lt_iff₀ hx).mp hN
  push_cast
  nlinarith

/-! ### Algebraic properties of `CR` and `a` -/

lemma CR_pos {k : ℕ} (hk : 1 ≤ k) : 0 < CR k := by
  unfold CR
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

lemma CR_one : CR 1 = 1 := by unfold CR; norm_num

lemma a_pos (k : ℕ) : 0 < a k := CR_pos (Nat.succ_pos k)

lemma a_nonneg (k : ℕ) : 0 ≤ a k := le_of_lt (a_pos k)

lemma CR_partial_fraction {k : ℕ} (hk : 1 ≤ k) :
    CR k = 2 / (k : ℝ) - 2 / ((k : ℝ) + 1) := by
  unfold CR
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk0, hk1]
  ring

lemma CR_tendsto_zero : Tendsto (fun N : ℕ => CR (N + 1)) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ => 2 / ((N : ℝ) + 1)) atTop (nhds 0) := by
    have := tendsto_const_nhds (x := (2 : ℝ)).mul (tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa [div_eq_mul_inv] using this
  have h2 : Tendsto (fun N : ℕ => 2 / ((N : ℝ) + 2)) atTop (nhds 0) := by
    have hcomp := h1.comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun N => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hsub : Tendsto (fun N : ℕ => 2 / ((N : ℝ) + 1) - 2 / ((N : ℝ) + 2)) atTop (nhds (0 - 0)) :=
    h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr (fun N => ?_)
  rw [CR_partial_fraction (Nat.succ_pos N)]
  push_cast
  ring_nf

lemma a_mul_S_high {k : ℕ} (hk : 1 ≤ k) :
    a k * (1 + 2 / (k : ℝ)) = CR k := by
  unfold a CR
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hk0, hk1, hk2]
  ring

lemma a_cycle_profit {k : ℕ} (hk : 1 ≤ k) :
    a k * (2 / (k : ℝ)) = CR k - CR (k + 1) := by
  have h := a_mul_S_high hk
  unfold a at h ⊢
  linarith

/-! ### Explicit evaluation lemmas for `S`, `phi`, `psi`, `V` -/

lemma S_of_nonpos {x : ℝ} (hx : x ≤ 0) : S x = 1 := by unfold S; simp [hx]
lemma S_zero : S 0 = 1 := S_of_nonpos le_rfl
lemma S_of_one_le {x : ℝ} (hx : 1 ≤ x) : S x = 3 := by unfold S; simp [not_le.mpr (lt_of_lt_of_le zero_lt_one hx), hx]
lemma S_one : S 1 = 3 := S_of_one_le le_rfl

lemma S_on_up {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx1 : sPt k ≤ x) (hx2 : x < tPt k) :
    S x = 1 + (2 / (k : ℝ)) * ((x - sPt k) / (tPt k - sPt k)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (sPt_pos hk) hx1
  have hx_lt1 : x < 1 := lt_of_lt_of_le hx2 (tPt_le_one hk)
  unfold S
  simp only [not_le.mpr hx_pos, not_le.mpr hx_lt1, ↓reduceIte]
  rw [idx_on_up hk hx1 hx2]
  have hodd : (2 * k - 1) % 2 = 1 := by omega
  have hdiv : (2 * k - 1 + 1) / 2 = k := by omega
  simp [hodd, hdiv]

lemma S_on_down {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx1 : tPt (k + 1) ≤ x) (hx2 : x < sPt k) :
    S x = 1 + (2 / ((k : ℝ) + 1)) * ((sPt k - x) / (sPt k - tPt (k + 1))) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (tPt_pos (by omega)) hx1
  have hx_lt1 : x < 1 := lt_trans hx2 (sPt_lt_one hk)
  unfold S
  simp only [not_le.mpr hx_pos, not_le.mpr hx_lt1, ↓reduceIte]
  rw [idx_on_down hk hx1 hx2]
  have heven : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [heven, hdiv]

lemma S_sPt {k : ℕ} (hk : 1 ≤ k) : S (sPt k) = 1 := by
  rw [S_on_up hk le_rfl (sPt_lt_tPt hk)]
  simp

lemma S_tPt {k : ℕ} (hk : 1 ≤ k) : S (tPt k) = 1 + 2 / (k : ℝ) := by
  rcases hk.eq_or_lt with rfl | hk2
  · rw [tPt_one, S_one]; norm_num
  · have hkm1 : 1 ≤ k - 1 := by omega
    have hsucc : k - 1 + 1 = k := by omega
    have ht : tPt k = tPt ((k - 1) + 1) := by rw [hsucc]
    have hlt : tPt k < sPt (k - 1) := by rw [ht]; exact tPt_succ_lt_sPt hkm1
    rw [S_on_down hkm1 (by rw [hsucc]) hlt]
    have hne : sPt (k - 1) - tPt (k - 1 + 1) ≠ 0 := by
      rw [hsucc]; exact ne_of_gt (sub_pos.mpr hlt)
    rw [hsucc]
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hsucc
    rw [hk_cast]
    have hne' : sPt (k - 1) - tPt k ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    rw [div_self hne', mul_one]

lemma phi_of_nonpos {x : ℝ} (hx : x ≤ 0) : phi x = 0 := by unfold phi; simp [hx]
lemma phi_zero : phi 0 = 0 := phi_of_nonpos le_rfl
lemma phi_of_one_le {x : ℝ} (hx : 1 ≤ x) : phi x = 0 := by
  unfold phi; simp [not_le.mpr (lt_of_lt_of_le zero_lt_one hx), hx]
lemma phi_one : phi 1 = 0 := phi_of_one_le le_rfl

lemma phi_on_up {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx1 : sPt k ≤ x) (hx2 : x < tPt k) :
    phi x = a k := by
  have hx_pos : 0 < x := lt_of_lt_of_le (sPt_pos hk) hx1
  have hx_lt1 : x < 1 := lt_of_lt_of_le hx2 (tPt_le_one hk)
  unfold phi
  simp only [not_le.mpr hx_pos, not_le.mpr hx_lt1, ↓reduceIte]
  rw [idx_on_up hk hx1 hx2]
  have hodd : (2 * k - 1) % 2 = 1 := by omega
  have hdiv : (2 * k - 1 + 1) / 2 = k := by omega
  simp [hodd, hdiv]

lemma phi_on_down {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx1 : tPt (k + 1) ≤ x) (hx2 : x < sPt k) :
    phi x = 0 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (tPt_pos (by omega)) hx1
  have hx_lt1 : x < 1 := lt_trans hx2 (sPt_lt_one hk)
  unfold phi
  simp only [not_le.mpr hx_pos, not_le.mpr hx_lt1, ↓reduceIte]
  rw [idx_on_down hk hx1 hx2]
  have heven : (2 * k) % 2 = 0 := by omega
  simp [heven]

lemma phi_sPt {k : ℕ} (hk : 1 ≤ k) : phi (sPt k) = a k :=
  phi_on_up hk le_rfl (sPt_lt_tPt hk)

lemma phi_tPt {k : ℕ} (hk : 1 ≤ k) : phi (tPt k) = 0 := by
  rcases hk.eq_or_lt with rfl | hk2
  · rw [tPt_one, phi_one]
  · have hkm1 : 1 ≤ k - 1 := by omega
    have hsucc : k - 1 + 1 = k := by omega
    exact phi_on_down hkm1 (by rw [hsucc]) (by rw [← hsucc]; exact tPt_succ_lt_sPt hkm1)

lemma psi_of_nonpos {x : ℝ} (hx : x ≤ 0) : psi x = 0 := by unfold psi; simp [hx]
lemma psi_zero : psi 0 = 0 := psi_of_nonpos le_rfl
lemma psi_of_one_le {x : ℝ} (hx : 1 ≤ x) : psi x = 1 := by
  unfold psi; simp [not_le.mpr (lt_of_lt_of_le zero_lt_one hx), hx]
lemma psi_one : psi 1 = 1 := psi_of_one_le le_rfl

lemma psi_on_up {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx1 : sPt k ≤ x) (hx2 : x < tPt k) :
    psi x = 0 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (sPt_pos hk) hx1
  have hx_lt1 : x < 1 := lt_of_lt_of_le hx2 (tPt_le_one hk)
  unfold psi
  simp only [not_le.mpr hx_pos, not_le.mpr hx_lt1, ↓reduceIte]
  rw [idx_on_up hk hx1 hx2]
  have hodd : (2 * k - 1) % 2 = 1 := by omega
  simp [hodd]

lemma psi_on_down {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx1 : tPt (k + 1) ≤ x) (hx2 : x < sPt k) :
    psi x = CR (k + 1) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (tPt_pos (by omega)) hx1
  have hx_lt1 : x < 1 := lt_trans hx2 (sPt_lt_one hk)
  unfold psi
  simp only [not_le.mpr hx_pos, not_le.mpr hx_lt1, ↓reduceIte]
  rw [idx_on_down hk hx1 hx2]
  have heven : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [heven, hdiv]

lemma V_zero : V 0 = 0 := by unfold V; simp [phi_zero, psi_zero]
lemma V_one : V 1 = 1 := by unfold V; simp [phi_one, psi_one]

lemma V_on_up {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx1 : sPt k ≤ x) (hx2 : x < tPt k) :
    V x = a k * S x := by
  unfold V
  rw [phi_on_up hk hx1 hx2, psi_on_up hk hx1 hx2, add_zero]

lemma V_on_down {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx1 : tPt (k + 1) ≤ x) (hx2 : x < sPt k) :
    V x = CR (k + 1) := by
  unfold V
  rw [phi_on_down hk hx1 hx2, psi_on_down hk hx1 hx2, zero_mul, zero_add]

/-! ### Requirement (2): Strict positivity and continuity of `S` on `[0, 1]` -/

lemma S_ge_one (x : ℝ) : 1 ≤ S x := by
  by_cases h0 : x ≤ 0
  · rw [S_of_nonpos h0]
  · by_cases h1 : 1 ≤ x
    · rw [S_of_one_le h1]; norm_num
    · push Not at h0 h1
      have ⟨hidx_pos, hlo, hhi⟩ := idx_bounds h0 h1
      by_cases hpar : idx x % 2 = 1
      · set k := (idx x + 1) / 2
        have hk : 1 ≤ k := by omega
        have hidx_eq : idx x = 2 * k - 1 := by omega
        have hx1 : sPt k ≤ x := by
          unfold sPt
          have : (idx x : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast (show idx x + 1 = 2 * k by omega)
          rwa [← this]
        have hx2 : x < tPt k := by
          unfold tPt
          have : (idx x : ℝ) = 2 * (k : ℝ) - 1 := by
            have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            rw [hidx_eq, Nat.cast_sub (by omega : 1 ≤ 2 * k)]
            push_cast; ring
          rwa [← this]
        rw [S_on_up hk hx1 hx2]
        have hnum : 0 ≤ x - sPt k := sub_nonneg.mpr hx1
        have hden : 0 < tPt k - sPt k := sub_pos.mpr (sPt_lt_tPt hk)
        have hcoeff : 0 ≤ 2 / (k : ℝ) := by positivity
        linarith [mul_nonneg hcoeff (div_nonneg hnum (le_of_lt hden))]
      · set k := idx x / 2
        have hk : 1 ≤ k := by omega
        have hidx_eq : idx x = 2 * k := by omega
        have hx1 : tPt (k + 1) ≤ x := by
          unfold tPt
          have : (idx x : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
            rw [hidx_eq]; push_cast; ring
          rwa [← this]
        have hx2 : x < sPt k := by
          unfold sPt
          have : (idx x : ℝ) = 2 * (k : ℝ) := by rw [hidx_eq]; push_cast; ring
          rwa [← this]
        rw [S_on_down hk hx1 hx2]
        have hnum : 0 ≤ sPt k - x := sub_nonneg.mpr (le_of_lt hx2)
        have hden : 0 < sPt k - tPt (k + 1) := sub_pos.mpr (tPt_succ_lt_sPt hk)
        have hcoeff : 0 ≤ 2 / ((k : ℝ) + 1) := by positivity
        linarith [mul_nonneg hcoeff (div_nonneg hnum (le_of_lt hden))]

lemma S_ge_one_on_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ S t := fun t _ => S_ge_one t

lemma S_pos_on_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < S t := fun t _ =>
  lt_of_lt_of_le zero_lt_one (S_ge_one t)

lemma S_le_on_Ico_tPt {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx0 : 0 ≤ x) (hxK : x < tPt K) :
    S x ≤ 1 + 2 / (K : ℝ) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [S_zero]
    have : 0 ≤ 2 / (K : ℝ) := by positivity
    linarith
  · have hx1 : x < 1 := lt_of_lt_of_le hxK (tPt_le_one hK)
    have ⟨hidx_pos, hlo, hhi⟩ := idx_bounds hx_pos hx1
    have hK_le_idx : 2 * K - 1 ≤ idx x := by
      have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hidx_r : (0 : ℝ) < (idx x : ℝ) := by exact_mod_cast hidx_pos
      unfold tPt at hxK
      have hlt : 1 / ((idx x : ℝ) + 1) < 1 / (2 * (K : ℝ) - 1) := lt_of_le_of_lt hlo hxK
      have hden_lt : 2 * (K : ℝ) - 1 < (idx x : ℝ) + 1 :=
        (one_div_lt_one_div (by positivity) (by linarith)).mp hlt
      have : 2 * K - 1 < idx x + 1 := by
        have hcast : ((2 * K - 1 : ℕ) : ℝ) < ((idx x + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * K)]; push_cast; linarith
        exact_mod_cast hcast
      omega
    by_cases hpar : idx x % 2 = 1
    · set k := (idx x + 1) / 2
      have hk_ge_K : K ≤ k := by omega
      have hk : 1 ≤ k := le_trans hK hk_ge_K
      have hidx_eq : idx x = 2 * k - 1 := by omega
      have hx1' : sPt k ≤ x := by
        unfold sPt
        have : (idx x : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast (show idx x + 1 = 2 * k by omega)
        rwa [← this]
      have hx2' : x < tPt k := by
        unfold tPt
        have : (idx x : ℝ) = 2 * (k : ℝ) - 1 := by
          have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          rw [hidx_eq, Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
        rwa [← this]
      rw [S_on_up hk hx1' hx2']
      have hfrac : (x - sPt k) / (tPt k - sPt k) ≤ 1 := by
        rw [div_le_one (sub_pos.mpr (sPt_lt_tPt hk))]; linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hbound : 2 / (k : ℝ) ≤ 2 / (K : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hK) (by exact_mod_cast hk_ge_K)
      calc
        1 + (2 / (k : ℝ)) * ((x - sPt k) / (tPt k - sPt k))
            ≤ 1 + (2 / (k : ℝ)) * 1 := by gcongr
        _ = 1 + 2 / (k : ℝ) := by ring
        _ ≤ 1 + 2 / (K : ℝ) := by linarith
    · set k := idx x / 2
      have hk_ge_K : K ≤ k := by omega
      have hk : 1 ≤ k := le_trans hK hk_ge_K
      have hidx_eq : idx x = 2 * k := by omega
      have hx1' : tPt (k + 1) ≤ x := by
        unfold tPt
        have : (idx x : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
          rw [hidx_eq]; push_cast; ring
        rwa [← this]
      have hx2' : x < sPt k := by
        unfold sPt
        have : (idx x : ℝ) = 2 * (k : ℝ) := by rw [hidx_eq]; push_cast; ring
        rwa [← this]
      rw [S_on_down hk hx1' hx2']
      have hfrac : (sPt k - x) / (sPt k - tPt (k + 1)) ≤ 1 := by
        rw [div_le_one (sub_pos.mpr (tPt_succ_lt_sPt hk))]; linarith
      have hbound : 2 / ((k : ℝ) + 1) ≤ 2 / (K : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hK)
        have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_K
        linarith
      calc
        1 + (2 / ((k : ℝ) + 1)) * ((sPt k - x) / (sPt k - tPt (k + 1)))
            ≤ 1 + (2 / ((k : ℝ) + 1)) * 1 := by gcongr
        _ = 1 + 2 / ((k : ℝ) + 1) := by ring
        _ ≤ 1 + 2 / (K : ℝ) := by linarith

lemma S_continuousWithinAt_zero : ContinuousWithinAt S (Set.Icc 0 1) 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨tPt (K + 1), tPt_pos (by omega), fun x hx hdist => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hdist
  rw [Real.dist_eq, S_zero, abs_of_nonneg (sub_nonneg.mpr (S_ge_one x))]
  have hle : S x ≤ 1 + 2 / ((K + 1 : ℕ) : ℝ) := S_le_on_Ico_tPt (by omega) hx.1 hdist
  have hlt : 2 / ((K + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hK
    push_cast
    nlinarith
  linarith

lemma S_continuousWithinAt_one : ContinuousWithinAt S (Set.Icc 0 1) 1 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlen : 0 < tPt 1 - sPt 1 := sub_pos.mpr (sPt_lt_tPt le_rfl)
  refine ⟨min (tPt 1 - sPt 1) (ε * (tPt 1 - sPt 1) / 4), by positivity, fun x hx hdist => ?_⟩
  rw [Real.dist_eq] at hdist
  rcases hx.2.eq_or_lt with rfl | hx_lt1
  · simp [hε]
  · have h1 : 1 - x < tPt 1 - sPt 1 := by
      have : |x - 1| < tPt 1 - sPt 1 := lt_of_lt_of_le hdist (min_le_left _ _)
      rw [abs_of_neg (by linarith)] at this; linarith
    have hs1_le : sPt 1 ≤ x := by rw [tPt_one] at h1; linarith [tPt_one]
    have hx_t1 : x < tPt 1 := by rw [tPt_one]; exact hx_lt1
    rw [S_on_up le_rfl hs1_le hx_t1, S_one, Real.dist_eq]
    have hsimp : 1 + (2 / ((1 : ℕ) : ℝ)) * ((x - sPt 1) / (tPt 1 - sPt 1)) - 3
        = -2 * ((1 - x) / (tPt 1 - sPt 1)) := by
      rw [tPt_one]
      have hne : (1 : ℝ) - sPt 1 ≠ 0 := by rw [← tPt_one]; exact ne_of_gt hlen
      push_cast; field_simp [hne]; ring
    rw [hsimp, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
    have hfrac_nonneg : 0 ≤ (1 - x) / (tPt 1 - sPt 1) := div_nonneg (by linarith) (le_of_lt hlen)
    rw [abs_of_nonneg hfrac_nonneg]
    have h2 : 1 - x < ε * (tPt 1 - sPt 1) / 4 := by
      have : |x - 1| < ε * (tPt 1 - sPt 1) / 4 := lt_of_lt_of_le hdist (min_le_right _ _)
      rw [abs_of_neg (by linarith)] at this; linarith
    have : (1 - x) / (tPt 1 - sPt 1) < ε / 4 := by
      rw [div_lt_iff₀ hlen]; linarith
    linarith

lemma S_continuousOn_up_closed {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn S (Set.Icc (sPt k) (tPt k)) := by
  let f : ℝ → ℝ := fun x => 1 + (2 / (k : ℝ)) * ((x - sPt k) / (tPt k - sPt k))
  have hf_cont : Continuous f := by fun_prop
  refine hf_cont.continuousOn.congr fun x hx => ?_
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [S_tPt hk]
    change 1 + 2 / (k : ℝ) = 1 + (2 / (k : ℝ)) * ((tPt k - sPt k) / (tPt k - sPt k))
    rw [div_self (ne_of_gt (sub_pos.mpr (sPt_lt_tPt hk))), mul_one]
  · exact S_on_up hk hx.1 hlt

lemma S_continuousOn_down_closed {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn S (Set.Icc (tPt (k + 1)) (sPt k)) := by
  let f : ℝ → ℝ := fun x => 1 + (2 / ((k : ℝ) + 1)) * ((sPt k - x) / (sPt k - tPt (k + 1)))
  have hf_cont : Continuous f := by fun_prop
  refine hf_cont.continuousOn.congr fun x hx => ?_
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [S_sPt hk]
    change 1 = 1 + (2 / ((k : ℝ) + 1)) * ((sPt k - sPt k) / (sPt k - tPt (k + 1)))
    simp
  · exact S_on_down hk hx.1 hlt

lemma S_continuousAt_sPt {k : ℕ} (hk : 1 ≤ k) : ContinuousAt S (sPt k) := by
  have hl : ContinuousWithinAt S (Set.Iic (sPt k)) (sPt k) := by
    have hmem : Set.Icc (tPt (k + 1)) (sPt k) ∈ 𝓝[≤] (sPt k) :=
      Icc_mem_nhdsLE (tPt_succ_lt_sPt hk)
    exact (S_continuousOn_down_closed hk (sPt k) ⟨le_of_lt (tPt_succ_lt_sPt hk), le_rfl⟩).mono_of_mem_nhdsWithin hmem
  have hr : ContinuousWithinAt S (Set.Ici (sPt k)) (sPt k) := by
    have hmem : Set.Icc (sPt k) (tPt k) ∈ 𝓝[≥] (sPt k) :=
      Icc_mem_nhdsGE (sPt_lt_tPt hk)
    exact (S_continuousOn_up_closed hk (sPt k) ⟨le_rfl, le_of_lt (sPt_lt_tPt hk)⟩).mono_of_mem_nhdsWithin hmem
  exact continuousAt_iff_continuous_left_right.mpr ⟨hl, hr⟩

lemma S_continuousAt_tPt {k : ℕ} (hk : 2 ≤ k) : ContinuousAt S (tPt k) := by
  have hkm1 : 1 ≤ k - 1 := by omega
  have hsucc : k - 1 + 1 = k := by omega
  have hl : ContinuousWithinAt S (Set.Iic (tPt k)) (tPt k) := by
    have hmem : Set.Icc (sPt k) (tPt k) ∈ 𝓝[≤] (tPt k) :=
      Icc_mem_nhdsLE (sPt_lt_tPt (by omega))
    exact (S_continuousOn_up_closed (by omega) (tPt k) ⟨le_of_lt (sPt_lt_tPt (by omega)), le_rfl⟩).mono_of_mem_nhdsWithin hmem
  have hr : ContinuousWithinAt S (Set.Ici (tPt k)) (tPt k) := by
    have hlt : tPt k < sPt (k - 1) := by rw [← hsucc]; exact tPt_succ_lt_sPt hkm1
    have hmem : Set.Icc (tPt k) (sPt (k - 1)) ∈ 𝓝[≥] (tPt k) := Icc_mem_nhdsGE hlt
    have hc := S_continuousOn_down_closed hkm1 (tPt k) ⟨by rw [hsucc], le_of_lt hlt⟩
    rw [hsucc] at hc
    exact hc.mono_of_mem_nhdsWithin hmem
  exact continuousAt_iff_continuous_left_right.mpr ⟨hl, hr⟩

/-- `S` is continuous on `[0, 1]`, including right-continuity at `0`. -/
theorem S_continuousOn : ContinuousOn S (Set.Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · exact S_continuousWithinAt_zero
  · rcases hx.2.eq_or_lt with rfl | hx_lt1
    · exact S_continuousWithinAt_one
    · have ⟨hidx_pos, hlo, hhi⟩ := idx_bounds hx_pos hx_lt1
      by_cases hpar : idx x % 2 = 1
      · set k := (idx x + 1) / 2
        have hk : 1 ≤ k := by omega
        have hidx_eq : idx x = 2 * k - 1 := by omega
        have hx1 : sPt k ≤ x := by
          unfold sPt
          have : (idx x : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast (show idx x + 1 = 2 * k by omega)
          rwa [← this]
        have hx2 : x < tPt k := by
          unfold tPt
          have : (idx x : ℝ) = 2 * (k : ℝ) - 1 := by
            have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            rw [hidx_eq, Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
          rwa [← this]
        rcases hx1.eq_or_lt with heq | hgt
        · rw [← heq]; exact (S_continuousAt_sPt hk).continuousWithinAt
        · have hmem : Set.Icc (sPt k) (tPt k) ∈ 𝓝 x := Icc_mem_nhds hgt hx2
          exact ((S_continuousOn_up_closed hk).continuousAt hmem).continuousWithinAt
      · set k := idx x / 2
        have hk : 1 ≤ k := by omega
        have hidx_eq : idx x = 2 * k := by omega
        have hx1 : tPt (k + 1) ≤ x := by
          unfold tPt
          have : (idx x : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
            rw [hidx_eq]; push_cast; ring
          rwa [← this]
        have hx2 : x < sPt k := by
          unfold sPt
          have : (idx x : ℝ) = 2 * (k : ℝ) := by rw [hidx_eq]; push_cast; ring
          rwa [← this]
        rcases hx1.eq_or_lt with heq | hgt
        · rw [← heq]; exact (S_continuousAt_tPt (by omega)).continuousWithinAt
        · have hmem : Set.Icc (tPt (k + 1)) (sPt k) ∈ 𝓝 x := Icc_mem_nhds hgt hx2
          exact ((S_continuousOn_down_closed hk).continuousAt hmem).continuousWithinAt


/-! ### Requirement (3): No short selling (`phi ≥ 0`) and no borrowing (`psi ≥ 0`) -/

theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  unfold phi
  dsimp only
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact a_nonneg _
  · exact le_rfl

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  unfold psi
  dsimp only
  split_ifs
  · exact le_rfl
  · norm_num
  · exact le_rfl
  · exact le_of_lt (CR_pos (Nat.succ_pos _))

theorem psi_nonneg_on_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ psi t := fun t _ => psi_nonneg t


/-! ### Requirements (4) & (5): Exact turnover `= 2`, profit `= 1`, and `eVariationOn phi [0, 1] = 2` -/

lemma sum_turnover_eq (N : ℕ) :
    (∑ k ∈ Finset.range N, 2 * a (k + 1)) = 2 * (1 - 2 / ((N : ℝ) + 2)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold a
    rw [CR_partial_fraction (by omega : 1 ≤ n + 2)]
    push_cast
    have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring

theorem hasSum_turnover : HasSum (fun k : ℕ => 2 * a (k + 1)) 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by linarith [a_nonneg (k + 1)])]
  have h : Tendsto (fun N : ℕ => 2 * (1 - 2 / ((N : ℝ) + 2))) atTop (nhds (2 * (1 - 0))) := by
    have hdiv : Tendsto (fun N : ℕ => 2 / ((N : ℝ) + 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (tendsto_const_nhds (x := (2 : ℝ)).mul (h1.comp (tendsto_add_atTop_nat 1)))
      simpa [Function.comp, div_eq_mul_inv, add_assoc, one_add_one_eq_two] using h2
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hdiv)
  rw [sub_zero, mul_one] at h
  exact h.congr (fun N => (sum_turnover_eq N).symm)

theorem hasSum_a : HasSum (fun k : ℕ => a (k + 1)) 1 := by
  have h := hasSum_turnover.mul_left (1 / 2 : ℝ)
  convert h using 1
  · ext k; ring
  · norm_num

lemma sum_profit_eq (N : ℕ) :
    (∑ k ∈ Finset.range N, a (k + 1) * (S (tPt (k + 1)) - S (sPt (k + 1))))
      = 1 - CR (N + 1) := by
  induction N with
  | zero => simp [CR_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, S_tPt (Nat.succ_pos n), S_sPt (Nat.succ_pos n)]
    have hsub : 1 + 2 / ((n + 1 : ℕ) : ℝ) - 1 = 2 / ((n + 1 : ℕ) : ℝ) := by ring
    rw [hsub, a_cycle_profit (Nat.succ_pos n)]
    ring

theorem hasSum_profit :
    HasSum (fun k : ℕ => a (k + 1) * (S (tPt (k + 1)) - S (sPt (k + 1)))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
    rw [S_tPt (Nat.succ_pos k), S_sPt (Nat.succ_pos k)]
    have hpos : 0 ≤ 2 / ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith [a_nonneg (k + 1)])]
  have h : Tendsto (fun N : ℕ => 1 - CR (N + 1)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub CR_tendsto_zero
  rw [sub_zero] at h
  exact h.congr (fun N => (sum_profit_eq N).symm)

/-! ### Exact total variation: `eVariationOn phi (Set.Icc 0 1) = 2` -/

/-- Exact jump-series representation of `phi`: for every `t ∈ [0, 1]`,
    `phi t = ∑_{sPt (k+1) ≤ t} a (k+1) - ∑_{tPt (k+1) ≤ t} a (k+1)`. -/
lemma summable_jump_s (t : ℝ) :
    Summable (fun k : ℕ => if sPt (k + 1) ≤ t then a (k + 1) else 0) :=
  Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl])
    (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _])
    hasSum_a.summable

lemma summable_jump_t (t : ℝ) :
    Summable (fun k : ℕ => if tPt (k + 1) ≤ t then a (k + 1) else 0) :=
  Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl])
    (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _])
    hasSum_a.summable

lemma phi_eq_jump_diff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phi t =
      (∑' k : ℕ, if sPt (k + 1) ≤ t then a (k + 1) else 0) -
      (∑' k : ℕ, if tPt (k + 1) ≤ t then a (k + 1) else 0) := by
  have hsub := (summable_jump_s t).tsum_sub (summable_jump_t t)
  rw [← hsub]
  have hterm : ∀ k : ℕ,
      (if sPt (k + 1) ≤ t then a (k + 1) else 0) - (if tPt (k + 1) ≤ t then a (k + 1) else 0) =
      if sPt (k + 1) ≤ t ∧ t < tPt (k + 1) then a (k + 1) else 0 := by
    intro k
    have hlt := sPt_lt_tPt (Nat.succ_pos k)
    by_cases hs : sPt (k + 1) ≤ t <;> by_cases htp : tPt (k + 1) ≤ t
    · simp [hs, htp, not_lt.mpr htp]
    · push Not at htp; simp [hs, not_le.mpr htp, htp]
    · exact absurd (le_trans (le_of_lt hlt) htp) hs
    · simp [hs, htp]
  simp_rw [hterm]
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [phi_zero]
    symm
    exact HasSum.tsum_eq (hasSum_zero.congr_fun fun k => by
      simp [not_le.mpr (sPt_pos (Nat.succ_pos k))])
  · rcases ht.2.eq_or_lt with rfl | ht_lt1
    · rw [phi_one]
      symm
      exact HasSum.tsum_eq (hasSum_zero.congr_fun fun k => by
        simp [not_lt.mpr (tPt_le_one (Nat.succ_pos k))])
    · have ⟨hidx_pos, hlo, hhi⟩ := idx_bounds ht_pos ht_lt1
      by_cases hpar : idx t % 2 = 1
      · set m := (idx t + 1) / 2
        have hm : 1 ≤ m := by omega
        have hidx_eq : idx t = 2 * m - 1 := by omega
        have hs_le : sPt m ≤ t := by
          unfold sPt
          have : (idx t : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast (show idx t + 1 = 2 * m by omega)
          rwa [← this]
        have ht_lt : t < tPt m := by
          unfold tPt
          have : (idx t : ℝ) = 2 * (m : ℝ) - 1 := by
            have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            rw [hidx_eq, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
          rwa [← this]
        rw [phi_on_up hm hs_le ht_lt]
        have huniq : ∀ k : ℕ, (sPt (k + 1) ≤ t ∧ t < tPt (k + 1)) ↔ k = m - 1 := by
          intro k
          constructor
          · rintro ⟨hk1, hk2⟩
            have hidx_k := idx_on_up (Nat.succ_pos k) hk1 hk2
            omega
          · rintro rfl
            rw [show m - 1 + 1 = m by omega]
            exact ⟨hs_le, ht_lt⟩
        simp_rw [huniq]
        rw [tsum_ite_eq (m - 1) (fun k => a (k + 1))]
        congr 1; omega
      · set m := idx t / 2
        have hm : 1 ≤ m := by omega
        have hidx_eq : idx t = 2 * m := by omega
        have ht_le : tPt (m + 1) ≤ t := by
          unfold tPt
          have : (idx t : ℝ) + 1 = 2 * ((m + 1 : ℕ) : ℝ) - 1 := by
            rw [hidx_eq]; push_cast; ring
          rwa [← this]
        have hs_gt : t < sPt m := by
          unfold sPt
          have : (idx t : ℝ) = 2 * (m : ℝ) := by rw [hidx_eq]; push_cast; ring
          rwa [← this]
        rw [phi_on_down hm ht_le hs_gt]
        symm
        exact HasSum.tsum_eq (hasSum_zero.congr_fun fun k => by
          have hfalse : ¬(sPt (k + 1) ≤ t ∧ t < tPt (k + 1)) := by
            rintro ⟨hk1, hk2⟩
            have hidx_k := idx_on_up (Nat.succ_pos k) hk1 hk2
            omega
          simp [hfalse])

lemma phi_sub_le_jump_sum {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    |phi v - phi u| ≤
      (∑' k : ℕ, if u < sPt (k + 1) ∧ sPt (k + 1) ≤ v then a (k + 1) else 0) +
      (∑' k : ℕ, if u < tPt (k + 1) ∧ tPt (k + 1) ≤ v then a (k + 1) else 0) := by
  have hs_u := summable_jump_s u
  have hs_v := summable_jump_s v
  have ht_u := summable_jump_t u
  have ht_v := summable_jump_t v
  have hsd :
      (∑' k : ℕ, if sPt (k + 1) ≤ v then a (k + 1) else 0) -
      (∑' k : ℕ, if sPt (k + 1) ≤ u then a (k + 1) else 0) =
      ∑' k : ℕ, if u < sPt (k + 1) ∧ sPt (k + 1) ≤ v then a (k + 1) else 0 := by
    rw [← hs_v.tsum_sub hs_u]
    congr 1; ext k
    by_cases h1 : sPt (k + 1) ≤ u
    · simp [h1, le_trans h1 huv, not_lt.mpr h1]
    · push Not at h1
      by_cases h2 : sPt (k + 1) ≤ v <;> simp [not_le.mpr h1, h1, h2]
  have htd :
      (∑' k : ℕ, if tPt (k + 1) ≤ v then a (k + 1) else 0) -
      (∑' k : ℕ, if tPt (k + 1) ≤ u then a (k + 1) else 0) =
      ∑' k : ℕ, if u < tPt (k + 1) ∧ tPt (k + 1) ≤ v then a (k + 1) else 0 := by
    rw [← ht_v.tsum_sub ht_u]
    congr 1; ext k
    by_cases h1 : tPt (k + 1) ≤ u
    · simp [h1, le_trans h1 huv, not_lt.mpr h1]
    · push Not at h1
      by_cases h2 : tPt (k + 1) ≤ v <;> simp [not_le.mpr h1, h1, h2]
  have hdiff : phi v - phi u =
      (∑' k : ℕ, if u < sPt (k + 1) ∧ sPt (k + 1) ≤ v then a (k + 1) else 0) -
      (∑' k : ℕ, if u < tPt (k + 1) ∧ tPt (k + 1) ≤ v then a (k + 1) else 0) := by
    rw [phi_eq_jump_diff v ⟨le_trans hu huv, hv⟩, phi_eq_jump_diff u ⟨hu, le_trans huv hv⟩, ← hsd, ← htd]
    ring
  rw [hdiff]
  have hsn : 0 ≤ ∑' k : ℕ, if u < sPt (k + 1) ∧ sPt (k + 1) ≤ v then a (k + 1) else 0 :=
    tsum_nonneg fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl]
  have htn : 0 ≤ ∑' k : ℕ, if u < tPt (k + 1) ∧ tPt (k + 1) ≤ v then a (k + 1) else 0 :=
    tsum_nonneg fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl]
  rw [abs_le]
  constructor <;> linarith

lemma sum_Ioc_partition {n : ℕ} {u : Fin (n + 1) → ℝ} (hmono : Monotone u) (x c : ℝ) :
    (∑ i : Fin n, if u i.castSucc < x ∧ x ≤ u i.succ then c else 0) =
      if u 0 < x ∧ x ≤ u ⟨n, Nat.lt_succ_self n⟩ then c else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (u := fun j => u j.castSucc) (fun i j hij => hmono hij)
    rw [show (∑ i : Fin m, if u i.castSucc.castSucc < x ∧ x ≤ u i.castSucc.succ then c else 0) =
        if u 0 < x ∧ x ≤ u ⟨m, by omega⟩ then c else 0 from hih]
    have h0m : u 0 ≤ u ⟨m, by omega⟩ := hmono (Fin.zero_le _)
    have hmm1 : u ⟨m, by omega⟩ ≤ u ⟨m + 1, by omega⟩ := hmono (by simp [Fin.le_def])
    have hlast_c : (Fin.last m).castSucc = ⟨m, by omega⟩ := rfl
    have hlast_s : (Fin.last m).succ = ⟨m + 1, by omega⟩ := rfl
    rw [hlast_c, hlast_s]
    by_cases h1 : u 0 < x
    · by_cases h2 : x ≤ u ⟨m, by omega⟩
      · simp [h1, h2, not_lt.mpr h2, le_trans h2 hmm1]
      · push Not at h2
        by_cases h3 : x ≤ u ⟨m + 1, by omega⟩ <;> simp [h1, not_le.mpr h2, h2, h3]
    · push Not at h1
      simp [not_lt.mpr h1, not_lt.mpr (le_trans h1 h0m)]

lemma sum_Ioc_partition_tsum {n : ℕ} {u : Fin (n + 1) → ℝ} (hmono : Monotone u)
    {p : ℕ → ℝ} :
    (∑ i : Fin n, ∑' k : ℕ, if u i.castSucc < p k ∧ p k ≤ u i.succ then a (k + 1) else 0) =
      ∑' k : ℕ, if u 0 < p k ∧ p k ≤ u ⟨n, Nat.lt_succ_self n⟩ then a (k + 1) else 0 := by
  have hsumm_i : ∀ i : Fin n,
      Summable (fun k : ℕ => if u i.castSucc < p k ∧ p k ≤ u i.succ then a (k + 1) else 0) :=
    fun i => Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _])
      hasSum_a.summable
  rw [← Summable.tsum_finsetSum (fun i _ => hsumm_i i)]
  congr 1; ext k
  exact sum_Ioc_partition hmono (p k) (a (k + 1))

lemma eVariationOn_phi_le_two : eVariationOn phi (Set.Icc 0 1) ≤ 2 := by
  rw [eVariationOn]
  refine iSup_le fun ⟨n, ⟨u, hmono, hmem⟩⟩ => ?_
  have hreal_le : (∑ i ∈ Finset.range n, |phi (u (i + 1)) - phi (u i)|) ≤ 2 := by
    have hsum_range : ∀ (p : ℕ → ℝ),
        (∑ i ∈ Finset.range n, ∑' k : ℕ, if u i < p k ∧ p k ≤ u (i + 1) then a (k + 1) else 0) =
        ∑' k : ℕ, if u 0 < p k ∧ p k ≤ u n then a (k + 1) else 0 := by
      intro p
      have hsumm_i : ∀ i : ℕ,
          Summable (fun k : ℕ => if u i < p k ∧ p k ≤ u (i + 1) then a (k + 1) else 0) :=
        fun i => Summable.of_nonneg_of_le
          (fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl])
          (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _])
          hasSum_a.summable
      rw [← Summable.tsum_finsetSum (fun i _ => hsumm_i i)]
      congr 1; ext k
      have h := sum_Ioc_partition (n := n) (u := fun j : Fin (n + 1) => u j.val)
        (fun i j hij => hmono hij) (p k) (a (k + 1))
      rw [← Fin.sum_univ_eq_sum_range]
      exact h
    have hs_le_one : ∀ (p : ℕ → ℝ),
        (∑' k : ℕ, if u 0 < p k ∧ p k ≤ u n then a (k + 1) else 0) ≤ ∑' k : ℕ, a (k + 1) :=
      fun p => Summable.tsum_le_tsum (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _])
        (Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl])
          (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _]) hasSum_a.summable)
        hasSum_a.summable
    calc
      (∑ i ∈ Finset.range n, |phi (u (i + 1)) - phi (u i)|)
          ≤ ∑ i ∈ Finset.range n,
              ((∑' k : ℕ, if u i < sPt (k + 1) ∧ sPt (k + 1) ≤ u (i + 1) then a (k + 1) else 0) +
               (∑' k : ℕ, if u i < tPt (k + 1) ∧ tPt (k + 1) ≤ u (i + 1) then a (k + 1) else 0)) :=
        Finset.sum_le_sum fun i _ =>
          phi_sub_le_jump_sum (hmem i).1 (hmono (Nat.le_succ i)) (hmem (i + 1)).2
      _ = (∑ i ∈ Finset.range n, ∑' k : ℕ, if u i < sPt (k + 1) ∧ sPt (k + 1) ≤ u (i + 1) then a (k + 1) else 0) +
          (∑ i ∈ Finset.range n, ∑' k : ℕ, if u i < tPt (k + 1) ∧ tPt (k + 1) ≤ u (i + 1) then a (k + 1) else 0) :=
        Finset.sum_add_distrib
      _ = (∑' k : ℕ, if u 0 < sPt (k + 1) ∧ sPt (k + 1) ≤ u n then a (k + 1) else 0) +
          (∑' k : ℕ, if u 0 < tPt (k + 1) ∧ tPt (k + 1) ≤ u n then a (k + 1) else 0) := by
        rw [hsum_range (fun k => sPt (k + 1)), hsum_range (fun k => tPt (k + 1))]
      _ ≤ (∑' k : ℕ, a (k + 1)) + (∑' k : ℕ, a (k + 1)) :=
        add_le_add (hs_le_one (fun k => sPt (k + 1))) (hs_le_one (fun k => tPt (k + 1)))
      _ = 1 + 1 := by rw [hasSum_a.tsum_eq]
      _ = 2 := by norm_num
  calc
    (∑ i ∈ Finset.range n, edist (phi (u (i + 1))) (phi (u i)))
        = ∑ i ∈ Finset.range n, ENNReal.ofReal |phi (u (i + 1)) - phi (u i)| := by
          simp [eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, |phi (u (i + 1)) - phi (u i)|) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hreal_le
    _ = 2 := by norm_num

lemma two_le_eVariationOn_phi : (2 : ENNReal) ≤ eVariationOn phi (Set.Icc 0 1) := by
  have hbound : ∀ N : ℕ,
      ENNReal.ofReal (∑ k ∈ Finset.range N, 2 * a (k + 1)) ≤ eVariationOn phi (Set.Icc 0 1) := by
    intro N
    -- Build the alternating sequence u (2*i) = tPt (N + 1 - i), u (2*i + 1) = sPt (N - i)
    -- for i = 0, ..., N-1, and u j = 1 for j ≥ 2*N (so it is `ℕ → ℝ` for `eVariationOn`).
    let u : ℕ → ℝ := fun j =>
      if j < 2 * N then
        if j % 2 = 0 then tPt (N + 1 - j / 2) else sPt (N - j / 2)
      else 1
    have hmono : Monotone u := by
      refine monotone_nat_of_le_succ fun j => ?_
      dsimp [u]
      by_cases hjN : j < 2 * N
      · by_cases hj1N : j + 1 < 2 * N
        · simp only [hjN, hj1N, ↓reduceIte]
          by_cases hj : j % 2 = 0
          · have hj1 : (j + 1) % 2 = 1 := by omega
            have hd : (j + 1) / 2 = j / 2 := by omega
            simp only [hj, hj1, hd, ↓reduceIte, one_ne_zero]
            have hlt : tPt (N - j / 2 + 1) < sPt (N - j / 2) :=
              tPt_succ_lt_sPt (by omega)
            have hidx : N + 1 - j / 2 = N - j / 2 + 1 := by omega
            rw [hidx]; exact le_of_lt hlt
          · have hj1 : (j + 1) % 2 = 0 := by omega
            have hjodd : j % 2 = 1 := by omega
            have hd : (j + 1) / 2 = j / 2 + 1 := by omega
            simp only [hjodd, hj1, hd, ↓reduceIte, one_ne_zero]
            have hidx : N + 1 - (j / 2 + 1) = N - j / 2 := by omega
            rw [hidx]; exact le_of_lt (sPt_lt_tPt (by omega))
        · simp only [hjN, hj1N, ↓reduceIte]
          split_ifs
          · exact tPt_le_one (by omega)
          · exact le_of_lt (sPt_lt_one (by omega))
      · have hj1N : ¬(j + 1 < 2 * N) := by omega
        simp [hjN, hj1N]
    have hmem : ∀ j : ℕ, u j ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      dsimp [u]
      split_ifs
      · exact ⟨le_of_lt (tPt_pos (by omega)), tPt_le_one (by omega)⟩
      · exact ⟨le_of_lt (sPt_pos (by omega)), le_of_lt (sPt_lt_one (by omega))⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hsum_eq :
        (∑ j ∈ Finset.range (2 * N), edist (phi (u (j + 1))) (phi (u j))) =
        ENNReal.ofReal (∑ k ∈ Finset.range N, 2 * a (k + 1)) := by
      have hterm : ∀ j ∈ Finset.range (2 * N),
          edist (phi (u (j + 1))) (phi (u j)) = ENNReal.ofReal (a (N - j / 2)) := by
        intro j hjmem
        have hjN : j < 2 * N := Finset.mem_range.mp hjmem
        dsimp [u]
        by_cases hj : j % 2 = 0
        · have hj1 : (j + 1) % 2 = 1 := by omega
          have hj1N : j + 1 < 2 * N := by omega
          have hd : (j + 1) / 2 = j / 2 := by omega
          simp only [hjN, hj1N, hj, hj1, hd, ↓reduceIte, one_ne_zero]
          rw [phi_sPt (by omega), phi_tPt (by omega), eDist_eq_eNorm_sub, sub_zero,
              Real.eNorm_eq_ofReal_abs, abs_of_nonneg (a_nonneg _)]
        · have hjodd : j % 2 = 1 := by omega
          have hj1 : (j + 1) % 2 = 0 := by omega
          have hd : (j + 1) / 2 = j / 2 + 1 := by omega
          by_cases hj1N : j + 1 < 2 * N
          · simp only [hjN, hj1N, hjodd, hj1, hd, ↓reduceIte, one_ne_zero]
            have hidx : N + 1 - (j / 2 + 1) = N - j / 2 := by omega
            rw [hidx, phi_tPt (by omega), phi_sPt (by omega), eDist_eq_eNorm_sub, zero_sub,
                Real.eNorm_eq_ofReal_abs, abs_neg, abs_of_nonneg (a_nonneg _)]
          · simp only [hjN, hj1N, hjodd, ↓reduceIte, one_ne_zero]
            rw [phi_one, phi_sPt (by omega), eDist_eq_eNorm_sub, zero_sub,
                Real.eNorm_eq_ofReal_abs, abs_neg, abs_of_nonneg (a_nonneg _)]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => a_nonneg _)]
      congr 1
      have hpair : ∀ n : ℕ,
          (∑ j ∈ Finset.range (2 * n), a (N - j / 2)) =
          ∑ i ∈ Finset.range n, 2 * a (N - i) := by
        intro n
        induction n with
        | zero => simp
        | succ r ihr =>
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ, ihr, Finset.sum_range_succ]
          have h1 : (2 * r) / 2 = r := by omega
          have h2 : (2 * r + 1) / 2 = r := by omega
          rw [h1, h2]; ring
      rw [hpair N]
      have hrev := Finset.sum_range_reflect (fun i => 2 * a (i + 1)) N
      rw [← hrev]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < N := Finset.mem_range.mp hi
      congr 2; omega
    calc
      ENNReal.ofReal (∑ k ∈ Finset.range N, 2 * a (k + 1))
          = ∑ j ∈ Finset.range (2 * N), edist (phi (u (j + 1))) (phi (u j)) := hsum_eq.symm
      _ ≤ eVariationOn phi (Set.Icc 0 1) := by
          rw [eVariationOn]
          exact le_iSup_of_le ⟨2 * N, ⟨u, hmono, hmem⟩⟩ le_rfl
  have htend : Tendsto (fun N : ℕ => ENNReal.ofReal (∑ k ∈ Finset.range N, 2 * a (k + 1)))
      atTop (nhds (ENNReal.ofReal 2)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hasSum_iff_tendsto_nat_of_nonneg (fun k => by linarith [a_nonneg (k + 1)]) 2).mp hasSum_turnover)
  have hle := le_of_tendsto htend (Filter.Eventually.of_forall hbound)
  simpa using hle

/-- Exact total variation of `phi` on `[0, 1]` equals `2` (hence bounded FV). -/
theorem eVariationOn_phi_Icc : eVariationOn phi (Set.Icc 0 1) = 2 :=
  le_antisymm eVariationOn_phi_le_two two_le_eVariationOn_phi


/-! ### Requirement (6): Proper Riemann–Stieltjes integral `V t = ∫_0^t phi dS` via integration by parts -/

/-- A tagged partition of `[a, b]`. -/
structure TaggedPartition (a b : ℝ) where
  n : ℕ
  pts : Fin (n + 1) → ℝ
  tag : Fin n → ℝ
  pts_zero : pts 0 = a
  pts_last : pts ⟨n, Nat.lt_succ_self n⟩ = b
  mono : Monotone pts
  tag_mem : ∀ i : Fin n, tag i ∈ Set.Icc (pts i.castSucc) (pts i.succ)

/-- Mesh size of a tagged partition. -/
noncomputable def TaggedPartition.mesh {a b : ℝ} (P : TaggedPartition a b) : ℝ :=
  if h : 0 < P.n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun (i : Fin P.n) => P.pts i.succ - P.pts i.castSucc)
  else 0

/-- Riemann–Stieltjes sum `∑_{i=0}^{n-1} f(ξ_i) (g(x_{i+1}) - g(x_i))`. -/
noncomputable def rsSum {a b : ℝ} (f g : ℝ → ℝ) (P : TaggedPartition a b) : ℝ :=
  ∑ i : Fin P.n, f (P.tag i) * (g (P.pts i.succ) - g (P.pts i.castSucc))

/-- Proper Riemann–Stieltjes integral definition (`Tendsto` as mesh `→ 0`). -/
def HasRiemannStieltjesIntegral (f g : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ P : TaggedPartition a b, P.mesh < δ → |rsSum f g P - I| < ε

/-- Padded tag sequence `q : Fin (n + 2) → ℝ` with `q 0 = a`, `q (i+1) = tag i`, `q (n+1) = b`. -/
def TaggedPartition.q {a b : ℝ} (P : TaggedPartition a b) : Fin (P.n + 2) → ℝ :=
  fun j =>
    if h0 : j.val = 0 then a
    else if h1 : j.val ≤ P.n then P.tag ⟨j.val - 1, by omega⟩
    else b

lemma TaggedPartition.q_zero {a b : ℝ} (P : TaggedPartition a b) : P.q 0 = a := by
  simp [TaggedPartition.q]

lemma TaggedPartition.q_last {a b : ℝ} (P : TaggedPartition a b) :
    P.q ⟨P.n + 1, by omega⟩ = b := by
  simp [TaggedPartition.q]

lemma TaggedPartition.q_mono {a b : ℝ} (P : TaggedPartition a b) (hab : a ≤ b) :
    Monotone P.q := by
  refine Fin.monotone_iff_le_succ.mpr fun j => ?_
  dsimp [TaggedPartition.q]
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : 1 ≤ P.n
    · simp only [h1, ↓reduceDIte]
      have ht := (P.tag_mem ⟨0, by omega⟩).1
      simpa [P.pts_zero] using ht
    · simp [h1, hab]
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : j.val < P.n
    · have hj_le : j.val ≤ P.n := le_of_lt h1
      have hj1_le : j.val + 1 ≤ P.n := by omega
      simp only [hj_le, hj1_le, ↓reduceDIte]
      have hhi := (P.tag_mem ⟨j.val - 1, by omega⟩).2
      have hlo := (P.tag_mem ⟨j.val, h1⟩).1
      have heq : (⟨j.val - 1, by omega⟩ : Fin P.n).succ = (⟨j.val, h1⟩ : Fin P.n).castSucc := by
        ext; simp; omega
      rw [heq] at hhi
      exact le_trans hhi hlo
    · have h1' : j.val = P.n := by omega
      have hj_le : j.val ≤ P.n := le_of_eq h1'
      have hj1_nle : ¬(j.val + 1 ≤ P.n) := by omega
      simp only [hj_le, hj1_nle, ↓reduceDIte]
      have hhi := (P.tag_mem ⟨j.val - 1, by omega⟩).2
      have heq : (⟨j.val - 1, by omega⟩ : Fin P.n).succ = ⟨P.n, Nat.lt_succ_self P.n⟩ := by
        ext; simp; omega
      rw [heq, P.pts_last] at hhi
      exact hhi

lemma TaggedPartition.pts_mem_q_interval {a b : ℝ} (P : TaggedPartition a b) (j : Fin (P.n + 1)) :
    P.pts j ∈ Set.Icc (P.q j.castSucc) (P.q j.succ) := by
  dsimp [TaggedPartition.q]
  constructor
  · by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]
      have : j = 0 := Fin.ext h0
      rw [this, P.pts_zero]
    · have hj_le : j.val ≤ P.n := by omega
      simp only [h0, hj_le, ↓reduceDIte]
      have hhi := (P.tag_mem ⟨j.val - 1, by omega⟩).2
      have heq : (⟨j.val - 1, by omega⟩ : Fin P.n).succ = j := by ext; simp; omega
      rwa [heq] at hhi
  · by_cases h1 : j.val < P.n
    · have hj1_le : j.val + 1 ≤ P.n := by omega
      simp only [hj1_le, ↓reduceDIte]
      have hlo := (P.tag_mem ⟨j.val, h1⟩).1
      have heq : (⟨j.val, h1⟩ : Fin P.n).castSucc = j := by ext; simp
      rwa [heq] at hlo
    · have hj_eq : j.val = P.n := by omega
      have hj1_nle : ¬(j.val + 1 ≤ P.n) := by omega
      simp only [hj1_nle, ↓reduceDIte]
      have : j = ⟨P.n, Nat.lt_succ_self P.n⟩ := Fin.ext hj_eq
      rw [this, P.pts_last]

lemma TaggedPartition.q_step_le_two_mesh {a b : ℝ} (P : TaggedPartition a b) (j : Fin (P.n + 1)) :
    P.q j.succ - P.q j.castSucc ≤ 2 * P.mesh := by
  have hmesh_ge : ∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc ≤ P.mesh := by
    intro i
    unfold TaggedPartition.mesh
    have hn : 0 < P.n := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    simp only [hn, ↓reduceDIte]
    exact Finset.le_sup' (fun k => P.pts k.succ - P.pts k.castSucc) (Finset.mem_univ i)
  have hmesh_nn : 0 ≤ P.mesh := by
    by_cases hn : 0 < P.n
    · exact le_trans (sub_nonneg.mpr (P.mono (Fin.castSucc_le_succ ⟨0, hn⟩))) (hmesh_ge ⟨0, hn⟩)
    · unfold TaggedPartition.mesh; simp [hn]
  have hleft : P.pts j - P.q j.castSucc ≤ P.mesh := by
    dsimp [TaggedPartition.q]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]
      have : j = 0 := Fin.ext h0
      rw [this, P.pts_zero, sub_self]; exact hmesh_nn
    · have hj_le : j.val ≤ P.n := by omega
      simp only [h0, hj_le, ↓reduceDIte]
      have hi := P.tag_mem ⟨j.val - 1, by omega⟩
      have heq : (⟨j.val - 1, by omega⟩ : Fin P.n).succ = j := by ext; simp; omega
      have h1 := hmesh_ge ⟨j.val - 1, by omega⟩
      rw [heq] at hi h1
      linarith [hi.1]
  have hright : P.q j.succ - P.pts j ≤ P.mesh := by
    dsimp [TaggedPartition.q]
    by_cases h1 : j.val < P.n
    · have hj1_le : j.val + 1 ≤ P.n := by omega
      simp only [hj1_le, ↓reduceDIte]
      have hi := P.tag_mem ⟨j.val, h1⟩
      have heq : (⟨j.val, h1⟩ : Fin P.n).castSucc = j := by ext; simp
      have h2 := hmesh_ge ⟨j.val, h1⟩
      rw [heq] at hi h2
      linarith [hi.2]
    · have hj_eq : j.val = P.n := by omega
      have hj1_nle : ¬(j.val + 1 ≤ P.n) := by omega
      simp only [hj1_nle, ↓reduceDIte]
      have : j = ⟨P.n, Nat.lt_succ_self P.n⟩ := Fin.ext hj_eq
      rw [this, P.pts_last, sub_self]; exact hmesh_nn
  linarith [hleft, hright]

/-- Exact summation-by-parts (Abel's lemma) for any tagged partition. -/
theorem rs_summation_by_parts {a b : ℝ} (f g : ℝ → ℝ) (P : TaggedPartition a b) :
    rsSum f g P =
      f b * g b - f a * g a -
      ∑ j : Fin (P.n + 1), g (P.pts j) * (f (P.q j.succ) - f (P.q j.castSucc)) := by
  have haux : ∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (q : Fin (n + 2) → ℝ),
      (∑ i : Fin n, f (q i.succ.castSucc) * (g (x i.succ) - g (x i.castSucc))) =
      f (q ⟨n + 1, by omega⟩) * g (x ⟨n, by omega⟩) - f (q 0) * g (x 0) -
      ∑ j : Fin (n + 1), g (x j) * (f (q j.succ) - f (q j.castSucc)) := by
    intro n
    induction n with
    | zero =>
      intro x q
      simp
      ring
    | succ m ih =>
      intro x q
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun j => x j.castSucc) (fun j => q j.castSucc)
      change (∑ i : Fin m, f (q i.succ.castSucc.castSucc) * (g (x i.succ.castSucc) - g (x i.castSucc.castSucc))) +
          f (q ⟨m + 1, by omega⟩) * (g (x ⟨m + 1, by omega⟩) - g (x ⟨m, by omega⟩)) = _
      rw [show (∑ i : Fin m, f (q i.succ.castSucc.castSucc) * (g (x i.succ.castSucc) - g (x i.castSucc.castSucc))) =
          f (q ⟨m + 1, by omega⟩) * g (x ⟨m, by omega⟩) - f (q 0) * g (x 0) -
          ∑ j : Fin (m + 1), g (x j.castSucc) * (f (q j.succ.castSucc) - f (q j.castSucc.castSucc)) from by
        simpa using hih]
      have hrhs :
          (∑ j : Fin (m + 2), g (x j) * (f (q j.succ) - f (q j.castSucc))) =
          (∑ j : Fin (m + 1), g (x j.castSucc) * (f (q j.succ.castSucc) - f (q j.castSucc.castSucc))) +
          g (x ⟨m + 1, by omega⟩) * (f (q ⟨m + 2, by omega⟩) - f (q ⟨m + 1, by omega⟩)) := by
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hrhs]
      ring
  have hspec := haux P.n P.pts P.q
  have hlhs : rsSum f g P =
      ∑ i : Fin P.n, f (P.q i.succ.castSucc) * (g (P.pts i.succ) - g (P.pts i.castSucc)) := by
    unfold rsSum
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    dsimp [TaggedPartition.q]
    have h1 : i.val + 1 ≤ P.n := by omega
    simp [h1]
  rw [hlhs, hspec, P.q_zero, P.q_last, P.pts_zero, P.pts_last]

/-- Exact dual Stieltjes integral `∫_0^t S dφ = ∑_{s_k ≤ t} a_k S(s_k) - ∑_{t_k ≤ t} a_k S(t_k)`. -/
noncomputable def dualInt (t : ℝ) : ℝ :=
  (∑' k : ℕ, if sPt (k + 1) ≤ t then a (k + 1) * S (sPt (k + 1)) else 0) -
  (∑' k : ℕ, if tPt (k + 1) ≤ t then a (k + 1) * S (tPt (k + 1)) else 0)

lemma summable_dual_s (t : ℝ) :
    Summable (fun k : ℕ => if sPt (k + 1) ≤ t then a (k + 1) * S (sPt (k + 1)) else 0) :=
  Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact mul_nonneg (a_nonneg _) (le_of_lt (lt_of_lt_of_le zero_lt_one (S_ge_one _))); exact le_rfl])
    (fun k => by split_ifs <;> [rw [S_sPt (Nat.succ_pos k), mul_one]; exact a_nonneg _])
    hasSum_a.summable

lemma summable_dual_t (t : ℝ) :
    Summable (fun k : ℕ => if tPt (k + 1) ≤ t then a (k + 1) * S (tPt (k + 1)) else 0) :=
  Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact mul_nonneg (a_nonneg _) (le_of_lt (lt_of_lt_of_le zero_lt_one (S_ge_one _))); exact le_rfl])
    (fun k => by
      split_ifs
      · rw [S_tPt (Nat.succ_pos k)]
        have : a (k + 1) * (1 + 2 / ((k + 1 : ℕ) : ℝ)) = CR (k + 1) := a_mul_S_high (Nat.succ_pos k)
        have hCR_le : CR (k + 1) ≤ 3 * a (k + 1) := by
          unfold a CR
          have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hk_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
          push_cast
          field_simp [ne_of_gt hk_pos]
          nlinarith
        linarith
      · exact mul_nonneg (by norm_num) (a_nonneg _))
    (hasSum_a.summable.mul_left 3)

lemma hasSum_cycle_diff_tail (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun k : ℕ => CR (m + k) - CR (m + k + 1)) (CR m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
    rw [← a_cycle_profit (by omega : 1 ≤ m + k)]
    exact mul_nonneg (a_nonneg _) (by positivity))]
  have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range N, (CR (m + k) - CR (m + k + 1))) = CR m - CR (m + N) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have htend : Tendsto (fun N : ℕ => CR m - CR (m + N)) atTop (nhds (CR m - 0)) := by
    apply tendsto_const_nhds.sub
    have hcomp := CR_tendsto_zero.comp (tendsto_add_atTop_nat (m - 1))
    refine hcomp.congr fun N => ?_
    simp only [Function.comp]
    congr 1; omega
  rw [sub_zero] at htend
  exact htend.congr (fun N => (hsum N).symm)

/-- Integration-by-parts identity connecting `phi`, `S`, `dualInt`, and `V` on `[0, 1]`. -/
theorem rs_ibp_eq_V (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phi t * S t - phi 0 * S 0 - dualInt t = V t := by
  rw [phi_zero, zero_mul, sub_zero]
  suffices h : dualInt t = -psi t by
    unfold V; rw [h]; ring
  unfold dualInt
  rw [← (summable_dual_s t).tsum_sub (summable_dual_t t)]
  have hterm : ∀ k : ℕ,
      (if sPt (k + 1) ≤ t then a (k + 1) * S (sPt (k + 1)) else 0) -
      (if tPt (k + 1) ≤ t then a (k + 1) * S (tPt (k + 1)) else 0) =
      (if tPt (k + 1) ≤ t then -(CR (k + 1) - CR (k + 2)) else 0) +
      (if sPt (k + 1) ≤ t ∧ t < tPt (k + 1) then a (k + 1) else 0) := by
    intro k
    have hlt := sPt_lt_tPt (Nat.succ_pos k)
    rw [S_sPt (Nat.succ_pos k), mul_one, S_tPt (Nat.succ_pos k), a_mul_S_high (Nat.succ_pos k)]
    by_cases hs : sPt (k + 1) ≤ t <;> by_cases htp : tPt (k + 1) ≤ t
    · simp only [hs, htp, ↓reduceIte, not_lt.mpr htp, and_false, add_zero]
      unfold a; ring
    · push Not at htp; simp [hs, not_le.mpr htp, htp]
    · exact absurd (le_trans (le_of_lt hlt) htp) hs
    · simp [hs, htp]
  simp_rw [hterm]
  have htail_shift_helper : ∀ (m : ℕ) (f : ℕ → ℝ), Summable f →
      (∑' k : ℕ, if m ≤ k then f k else 0) = ∑' j : ℕ, f (m + j) := by
    intro m f hf
    have hfs : Summable (fun k : ℕ => if m ≤ k then f k else 0) :=
      Summable.of_norm_bounded hf.norm fun k => by split_ifs <;> simp
    have h1 := (hfs.sum_add_tsum_nat_add m).symm
    rw [h1]
    have hzero : (∑ k ∈ Finset.range m, if m ≤ k then f k else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => ite_eq_right (not_le.mpr (Finset.mem_range.mp hk))
    rw [hzero, zero_add]
    congr 1; ext j
    rw [ite_eq_left (Nat.le_add_left m j), add_comm]
  have hs_diff : Summable (fun k : ℕ => CR (k + 1) - CR (k + 2)) := by
    refine (hasSum_cycle_diff_tail 1 le_rfl).summable.congr fun k => ?_
    have h1 : 1 + k = k + 1 := by omega
    rw [h1]
  have hs1 : Summable (fun k : ℕ => if tPt (k + 1) ≤ t then -(CR (k + 1) - CR (k + 2)) else 0) :=
    Summable.of_norm_bounded (g := fun k => CR (k + 1) - CR (k + 2)) hs_diff
      (fun k => by
        have hnn : 0 ≤ CR (k + 1) - CR (k + 2) := by
          rw [← a_cycle_profit (Nat.succ_pos k)]
          exact mul_nonneg (a_nonneg _) (by positivity)
        split_ifs
        · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn]
        · simp [hnn])
  have hs2 : Summable (fun k : ℕ => if sPt (k + 1) ≤ t ∧ t < tPt (k + 1) then a (k + 1) else 0) :=
    Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _])
      hasSum_a.summable
  rw [hs1.tsum_add hs2]
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [psi_zero, neg_zero]
    have h1 : ∀ k : ℕ, (if tPt (k + 1) ≤ 0 then -(CR (k + 1) - CR (k + 2)) else 0) = 0 :=
      fun k => ite_eq_right (not_le.mpr (tPt_pos (Nat.succ_pos k)))
    have h2 : ∀ k : ℕ, (if sPt (k + 1) ≤ 0 ∧ 0 < tPt (k + 1) then a (k + 1) else 0) = 0 :=
      fun k => ite_eq_right (fun h => not_le.mpr (sPt_pos (Nat.succ_pos k)) h.1)
    rw [HasSum.tsum_eq (hasSum_zero.congr_fun fun k => h1 k),
        HasSum.tsum_eq (hasSum_zero.congr_fun fun k => h2 k), add_zero]
  · rcases ht.2.eq_or_lt with rfl | ht_lt1
    · rw [psi_one]
      have h1 : ∀ k : ℕ, (if tPt (k + 1) ≤ 1 then -(CR (k + 1) - CR (k + 2)) else 0) = -(CR (k + 1) - CR (k + 2)) :=
        fun k => ite_eq_left (tPt_le_one (Nat.succ_pos k))
      have h2 : ∀ k : ℕ, (if sPt (k + 1) ≤ 1 ∧ 1 < tPt (k + 1) then a (k + 1) else 0) = 0 :=
        fun k => ite_eq_right (fun h => not_lt.mpr (tPt_le_one (Nat.succ_pos k)) h.2)
      simp_rw [h1, h2, tsum_zero, add_zero]
      rw [tsum_neg]
      have htail := hasSum_cycle_diff_tail 1 le_rfl
      rw [CR_one] at htail
      have heq : (∑' k : ℕ, (CR (k + 1) - CR (k + 2))) = 1 := by
        rw [← htail.tsum_eq]; congr 1; ext k
        have h1' : k + 1 = 1 + k := by omega
        have h2' : k + 2 = 1 + k + 1 := by omega
        rw [h1', h2']
      rw [heq]
    · have ⟨hidx_pos, hlo, hhi⟩ := idx_bounds ht_pos ht_lt1
      by_cases hpar : idx t % 2 = 1
      · set m := (idx t + 1) / 2
        have hm : 1 ≤ m := by omega
        have hidx_eq : idx t = 2 * m - 1 := by omega
        have hs_le : sPt m ≤ t := by
          unfold sPt
          have : (idx t : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast (show idx t + 1 = 2 * m by omega)
          rwa [← this]
        have ht_lt : t < tPt m := by
          unfold tPt
          have : (idx t : ℝ) = 2 * (m : ℝ) - 1 := by
            have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            rw [hidx_eq, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
          rwa [← this]
        rw [psi_on_up hm hs_le ht_lt, neg_zero]
        have h2 : ∀ k : ℕ, (sPt (k + 1) ≤ t ∧ t < tPt (k + 1)) ↔ k = m - 1 := by
          intro k; constructor
          · rintro ⟨hk1, hk2⟩; have := idx_on_up (Nat.succ_pos k) hk1 hk2; omega
          · rintro rfl; rw [show m - 1 + 1 = m by omega]; exact ⟨hs_le, ht_lt⟩
        simp_rw [h2]
        rw [tsum_ite_eq (m - 1) (fun k => a (k + 1)), show m - 1 + 1 = m by omega]
        have h1_iff : ∀ k : ℕ, tPt (k + 1) ≤ t ↔ m ≤ k := by
          intro k; constructor
          · intro hkt
            by_contra hlt; push Not at hlt
            have := tPt_le_of_le (Nat.succ_pos k) (by omega : k + 1 ≤ m)
            linarith
          · intro hmk
            have h1 : tPt (k + 1) ≤ tPt (m + 1) := tPt_le_of_le (by omega) (by omega)
            exact le_trans h1 (le_trans (le_of_lt (tPt_succ_lt_sPt hm)) hs_le)
        simp_rw [h1_iff]
        rw [htail_shift_helper m (fun k => -(CR (k + 1) - CR (k + 2))) hs_diff.neg, tsum_neg]
        have heq_t : (∑' j : ℕ, (CR (m + j + 1) - CR (m + j + 2))) = CR (m + 1) := by
          rw [← (hasSum_cycle_diff_tail (m + 1) (by omega)).tsum_eq]
          congr 1; ext j
          have e1 : m + j + 1 = m + 1 + j := by omega
          have e2 : m + j + 2 = m + 1 + j + 1 := by omega
          rw [e1, e2]
        rw [heq_t]; unfold a; ring
      · set m := idx t / 2
        have hm : 1 ≤ m := by omega
        have hidx_eq : idx t = 2 * m := by omega
        have ht_le : tPt (m + 1) ≤ t := by
          unfold tPt
          have : (idx t : ℝ) + 1 = 2 * ((m + 1 : ℕ) : ℝ) - 1 := by
            rw [hidx_eq]; push_cast; ring
          rwa [← this]
        have hs_gt : t < sPt m := by
          unfold sPt
          have : (idx t : ℝ) = 2 * (m : ℝ) := by rw [hidx_eq]; push_cast; ring
          rwa [← this]
        rw [psi_on_down hm ht_le hs_gt]
        have h2 : ∀ k : ℕ, ¬(sPt (k + 1) ≤ t ∧ t < tPt (k + 1)) := by
          intro k; rintro ⟨hk1, hk2⟩; have := idx_on_up (Nat.succ_pos k) hk1 hk2; omega
        simp_rw [ite_eq_right (h2 _), tsum_zero, add_zero]
        have h1_iff : ∀ k : ℕ, tPt (k + 1) ≤ t ↔ m ≤ k := by
          intro k; constructor
          · intro hkt
            by_contra hlt; push Not at hlt
            have h1 : sPt m ≤ tPt (k + 1) := by
              have : tPt m ≤ tPt (k + 1) := tPt_le_of_le (Nat.succ_pos k) (by omega : k + 1 ≤ m)
              exact le_trans (le_of_lt (sPt_lt_tPt hm)) this
            linarith
          · intro hmk
            exact le_trans (tPt_le_of_le (by omega) (by omega)) ht_le
        simp_rw [h1_iff]
        rw [htail_shift_helper m (fun k => -(CR (k + 1) - CR (k + 2))) hs_diff.neg, tsum_neg]
        have heq_t : (∑' j : ℕ, (CR (m + j + 1) - CR (m + j + 2))) = CR (m + 1) := by
          rw [← (hasSum_cycle_diff_tail (m + 1) (by omega)).tsum_eq]
          congr 1; ext j
          have e1 : m + j + 1 = m + 1 + j := by omega
          have e2 : m + j + 2 = m + 1 + j + 1 := by omega
          rw [e1, e2]
        rw [heq_t]

/-- For every `t ∈ [0, 1]`, the proper Riemann–Stieltjes integral `∫_0^t phi dS` exists
    and equals `V t`. -/
theorem hasRiemannStieltjesIntegral_V (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasRiemannStieltjesIntegral phi S 0 t (V t) := by
  intro ε hε
  have huc : UniformContinuousOn S (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous S_continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 3) (by positivity)
  refine ⟨δ / 2, by positivity, fun P hmesh => ?_⟩
  have hab : (0 : ℝ) ≤ t := ht.1
  have hq_mono := P.q_mono hab
  have hq0 : P.q 0 = 0 := P.q_zero
  have hqn : P.q ⟨P.n + 1, by omega⟩ = t := P.q_last
  have hq_mem : ∀ j : Fin (P.n + 2), P.q j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨le_trans (le_of_eq hq0.symm) (hq_mono (Fin.zero_le j)),
     le_trans (hq_mono (Fin.le_last j)) (le_trans (le_of_eq hqn) ht.2)⟩
  have hpts_mem : ∀ j : Fin (P.n + 1), P.pts j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨le_trans (le_of_eq P.pts_zero.symm) (P.mono (Fin.zero_le j)),
     le_trans (P.mono (Fin.le_last j)) (le_trans (le_of_eq P.pts_last) ht.2)⟩
  -- Rewrite rsSum - V t via Abel summation and integration by parts
  have hdiff : rsSum phi S P - V t =
      dualInt t - ∑ j : Fin (P.n + 1), S (P.pts j) * (phi (P.q j.succ) - phi (P.q j.castSucc)) := by
    rw [rs_summation_by_parts, ← rs_ibp_eq_V t ht]
    ring
  rw [hdiff]
  -- Split dualInt t across the intervals (q j, q (j+1)]
  have hsplit_s :
      (∑' k : ℕ, if sPt (k + 1) ≤ t then a (k + 1) * S (sPt (k + 1)) else 0) =
      ∑ j : Fin (P.n + 1), ∑' k : ℕ,
        if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ
        then a (k + 1) * S (sPt (k + 1)) else 0 := by
    have hs_j : ∀ j : Fin (P.n + 1),
        Summable (fun k : ℕ => if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ
          then a (k + 1) * S (sPt (k + 1)) else 0) :=
      fun j => Summable.of_nonneg_of_le
        (fun k => by split_ifs <;> [exact mul_nonneg (a_nonneg _) (le_of_lt (lt_of_lt_of_le zero_lt_one (S_ge_one _))); exact le_rfl])
        (fun k => by split_ifs <;> [rw [S_sPt (Nat.succ_pos k), mul_one]; exact a_nonneg _])
        hasSum_a.summable
    rw [← Summable.tsum_finsetSum (fun j _ => hs_j j)]
    congr 1; ext k
    have hp := sum_Ioc_partition hq_mono (sPt (k + 1)) (a (k + 1) * S (sPt (k + 1)))
    rw [hq0, hqn] at hp
    simp only [sPt_pos (Nat.succ_pos k), true_and] at hp
    exact hp.symm
  have hsplit_t :
      (∑' k : ℕ, if tPt (k + 1) ≤ t then a (k + 1) * S (tPt (k + 1)) else 0) =
      ∑ j : Fin (P.n + 1), ∑' k : ℕ,
        if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ
        then a (k + 1) * S (tPt (k + 1)) else 0 := by
    have ht_j : ∀ j : Fin (P.n + 1),
        Summable (fun k : ℕ => if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ
          then a (k + 1) * S (tPt (k + 1)) else 0) :=
      fun j => Summable.of_nonneg_of_le
        (fun k => by split_ifs <;> [exact mul_nonneg (a_nonneg _) (le_of_lt (lt_of_lt_of_le zero_lt_one (S_ge_one _))); exact le_rfl])
        (fun k => by
          split_ifs
          · rw [S_tPt (Nat.succ_pos k)]
            have : a (k + 1) * (1 + 2 / ((k + 1 : ℕ) : ℝ)) = CR (k + 1) := a_mul_S_high (Nat.succ_pos k)
            have hCR_le : CR (k + 1) ≤ 3 * a (k + 1) := by
              unfold a CR
              have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
              have hk_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
              push_cast; field_simp [ne_of_gt hk_pos]; nlinarith
            linarith
          · exact mul_nonneg (by norm_num) (a_nonneg _))
        (hasSum_a.summable.mul_left 3)
    rw [← Summable.tsum_finsetSum (fun j _ => ht_j j)]
    congr 1; ext k
    have hp := sum_Ioc_partition hq_mono (tPt (k + 1)) (a (k + 1) * S (tPt (k + 1)))
    rw [hq0, hqn] at hp
    simp only [tPt_pos (Nat.succ_pos k), true_and] at hp
    exact hp.symm
  -- Bound the error on each interval (q j, q (j+1)]
  have hterm_bound : ∀ j : Fin (P.n + 1),
      |(∑' k : ℕ, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ
          then a (k + 1) * S (sPt (k + 1)) else 0) -
       (∑' k : ℕ, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ
          then a (k + 1) * S (tPt (k + 1)) else 0) -
       S (P.pts j) * (phi (P.q j.succ) - phi (P.q j.castSucc))| ≤
      (ε / 3) *
        ((∑' k : ℕ, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0) +
         (∑' k : ℕ, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0)) := by
    intro j
    have hphi_j : phi (P.q j.succ) - phi (P.q j.castSucc) =
        (∑' k : ℕ, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0) -
        (∑' k : ℕ, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0) := by
      have hs1 := summable_jump_s (P.q j.succ)
      have hs0 := summable_jump_s (P.q j.castSucc)
      have ht1 := summable_jump_t (P.q j.succ)
      have ht0 := summable_jump_t (P.q j.castSucc)
      rw [phi_eq_jump_diff (P.q j.succ) (hq_mem j.succ),
          phi_eq_jump_diff (P.q j.castSucc) (hq_mem j.castSucc)]
      have hsd : (∑' k : ℕ, if sPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0) -
          (∑' k : ℕ, if sPt (k + 1) ≤ P.q j.castSucc then a (k + 1) else 0) =
          ∑' k : ℕ, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0 := by
        rw [← hs1.tsum_sub hs0]; congr 1; ext k
        have hle := hq_mono (Fin.castSucc_le_succ j)
        by_cases h1 : sPt (k + 1) ≤ P.q j.castSucc
        · simp [h1, le_trans h1 hle, not_lt.mpr h1]
        · push Not at h1
          by_cases h2 : sPt (k + 1) ≤ P.q j.succ <;> simp [not_le.mpr h1, h1, h2]
      have htd : (∑' k : ℕ, if tPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0) -
          (∑' k : ℕ, if tPt (k + 1) ≤ P.q j.castSucc then a (k + 1) else 0) =
          ∑' k : ℕ, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0 := by
        rw [← ht1.tsum_sub ht0]; congr 1; ext k
        have hle := hq_mono (Fin.castSucc_le_succ j)
        by_cases h1 : tPt (k + 1) ≤ P.q j.castSucc
        · simp [h1, le_trans h1 hle, not_lt.mpr h1]
        · push Not at h1
          by_cases h2 : tPt (k + 1) ≤ P.q j.succ <;> simp [not_le.mpr h1, h1, h2]
      rw [← hsd, ← htd]; ring
    rw [hphi_j, mul_sub]
    have hstep_lt : P.q j.succ - P.q j.castSucc < δ := by
      have := P.q_step_le_two_mesh j; linarith
    have hpts_q := P.pts_mem_q_interval j
    have hS_close : ∀ z ∈ Set.Ioc (P.q j.castSucc) (P.q j.succ), |S z - S (P.pts j)| < ε / 3 := by
      intro z hz
      have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (hq_mem j.castSucc).1 (le_of_lt hz.1), le_trans hz.2 (hq_mem j.succ).2⟩
      have hdist : dist z (P.pts j) < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1, hz.2, hpts_q.1, hpts_q.2]
      have := hδ z hz_mem (P.pts j) (hpts_mem j) hdist
      rwa [Real.dist_eq] at this
    have hsumm_sa : Summable (fun k : ℕ =>
        if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl])
        (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _]) hasSum_a.summable
    have hsumm_ta : Summable (fun k : ℕ =>
        if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl])
        (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _]) hasSum_a.summable
    have hsumm_sS : Summable (fun k : ℕ =>
        if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) * S (sPt (k + 1)) else 0) :=
      Summable.of_nonneg_of_le
        (fun k => by split_ifs <;> [exact mul_nonneg (a_nonneg _) (le_of_lt (lt_of_lt_of_le zero_lt_one (S_ge_one _))); exact le_rfl])
        (fun k => by split_ifs <;> [rw [S_sPt (Nat.succ_pos k), mul_one]; exact a_nonneg _]) hasSum_a.summable
    have hsumm_tS : Summable (fun k : ℕ =>
        if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) * S (tPt (k + 1)) else 0) :=
      Summable.of_nonneg_of_le
        (fun k => by split_ifs <;> [exact mul_nonneg (a_nonneg _) (le_of_lt (lt_of_lt_of_le zero_lt_one (S_ge_one _))); exact le_rfl])
        (fun k => by
          split_ifs
          · rw [S_tPt (Nat.succ_pos k)]
            have : a (k + 1) * (1 + 2 / ((k + 1 : ℕ) : ℝ)) = CR (k + 1) := a_mul_S_high (Nat.succ_pos k)
            have hCR_le : CR (k + 1) ≤ 3 * a (k + 1) := by
              unfold a CR
              have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
              have hk_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
              push_cast; field_simp [ne_of_gt hk_pos]; nlinarith
            linarith
          · exact mul_nonneg (by norm_num) (a_nonneg _))
        (hasSum_a.summable.mul_left 3)
    have hbound_one : ∀ (p : ℕ → ℝ)
        (hp_S : Summable (fun k : ℕ => if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) * S (p k) else 0))
        (hp_a : Summable (fun k : ℕ => if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) else 0)),
        |(∑' k : ℕ, if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) * S (p k) else 0) -
          S (P.pts j) * (∑' k : ℕ, if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) else 0)| ≤
        (ε / 3) * (∑' k : ℕ, if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) else 0) := by
      intro p hp_S hp_a
      rw [← tsum_mul_left, ← hp_S.tsum_sub (hp_a.mul_left (S (P.pts j))), ← tsum_mul_left]
      have hterm_le : ∀ k : ℕ,
          |(if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) * S (p k) else 0) -
            S (P.pts j) * (if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) else 0)| ≤
          (ε / 3) * (if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) else 0) := by
        intro k
        by_cases hk : P.q j.castSucc < p k ∧ p k ≤ P.q j.succ
        · rw [ite_eq_left hk, ite_eq_left hk]
          have : a (k + 1) * S (p k) - S (P.pts j) * a (k + 1) = a (k + 1) * (S (p k) - S (P.pts j)) := by ring
          rw [this, abs_mul, abs_of_nonneg (a_nonneg _)]
          have hc := le_of_lt (hS_close (p k) hk)
          nlinarith [a_nonneg (k + 1)]
        · simp [hk]
      have hnorm : Summable (fun k : ℕ =>
          ‖(if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) * S (p k) else 0) -
            S (P.pts j) * (if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) else 0)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => by simpa [Real.norm_eq_abs] using hterm_le k) (hp_a.mul_left (ε / 3))
      calc
        |∑' k, ((if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) * S (p k) else 0) -
            S (P.pts j) * (if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) else 0))|
            ≤ ∑' k, ‖(if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) * S (p k) else 0) -
                S (P.pts j) * (if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) else 0)‖ :=
              by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' k, (ε / 3) * (if P.q j.castSucc < p k ∧ p k ≤ P.q j.succ then a (k + 1) else 0) :=
              Summable.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hterm_le k)
                hnorm (hp_a.mul_left (ε / 3))
    have hb_s := hbound_one (fun k => sPt (k + 1)) hsumm_sS hsumm_sa
    have hb_t := hbound_one (fun k => tPt (k + 1)) hsumm_tS hsumm_ta
    have hrearr :
        (∑' k, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) * S (sPt (k + 1)) else 0) -
        (∑' k, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) * S (tPt (k + 1)) else 0) -
        (S (P.pts j) * (∑' k, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0) -
         S (P.pts j) * (∑' k, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0)) =
        ((∑' k, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) * S (sPt (k + 1)) else 0) -
         S (P.pts j) * (∑' k, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0)) -
        ((∑' k, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) * S (tPt (k + 1)) else 0) -
         S (P.pts j) * (∑' k, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0)) := by ring
    rw [hrearr]
    calc
      |_| ≤ |(∑' k, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) * S (sPt (k + 1)) else 0) -
              S (P.pts j) * (∑' k, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0)| +
            |(∑' k, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) * S (tPt (k + 1)) else 0) -
              S (P.pts j) * (∑' k, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0)| :=
            abs_sub _ _
      _ ≤ (ε / 3) * _ + (ε / 3) * _ := add_le_add hb_s hb_t
      _ = (ε / 3) * (_ + _) := by ring
  -- Combine over all j ∈ Fin (P.n + 1)
  have hrewrite :
      dualInt t - ∑ j : Fin (P.n + 1), S (P.pts j) * (phi (P.q j.succ) - phi (P.q j.castSucc)) =
      ∑ j : Fin (P.n + 1),
        ((∑' k : ℕ, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ
            then a (k + 1) * S (sPt (k + 1)) else 0) -
         (∑' k : ℕ, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ
            then a (k + 1) * S (tPt (k + 1)) else 0) -
         S (P.pts j) * (phi (P.q j.succ) - phi (P.q j.castSucc))) := by
    unfold dualInt
    rw [hsplit_s, hsplit_t, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [hrewrite]
  have htot_le :
      (∑ j : Fin (P.n + 1),
        ((∑' k : ℕ, if P.q j.castSucc < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0) +
         (∑' k : ℕ, if P.q j.castSucc < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q j.succ then a (k + 1) else 0))) ≤ 2 := by
    rw [Finset.sum_add_distrib]
    have hps := sum_Ioc_partition_tsum (u := P.q) hq_mono (p := fun k => sPt (k + 1))
    have hpt := sum_Ioc_partition_tsum (u := P.q) hq_mono (p := fun k => tPt (k + 1))
    rw [hps, hpt]
    have hs_le : (∑' k : ℕ, if P.q 0 < sPt (k + 1) ∧ sPt (k + 1) ≤ P.q ⟨P.n + 1, Nat.lt_succ_self _⟩
        then a (k + 1) else 0) ≤ 1 := by
      rw [← hasSum_a.tsum_eq]
      exact Summable.tsum_le_tsum (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _])
        (Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl])
          (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _]) hasSum_a.summable)
        hasSum_a.summable
    have ht_le : (∑' k : ℕ, if P.q 0 < tPt (k + 1) ∧ tPt (k + 1) ≤ P.q ⟨P.n + 1, Nat.lt_succ_self _⟩
        then a (k + 1) else 0) ≤ 1 := by
      rw [← hasSum_a.tsum_eq]
      exact Summable.tsum_le_tsum (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _])
        (Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact a_nonneg _; exact le_rfl])
          (fun k => by split_ifs <;> [exact le_rfl; exact a_nonneg _]) hasSum_a.summable)
        hasSum_a.summable
    linarith
  calc
    |∑ j : Fin (P.n + 1), _|
        ≤ ∑ j : Fin (P.n + 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (P.n + 1), (ε / 3) * _ := Finset.sum_le_sum fun j _ => hterm_bound j
    _ = (ε / 3) * ∑ j : Fin (P.n + 1), _ := (Finset.mul_sum _ _ _).symm
    _ ≤ (ε / 3) * 2 := by gcongr
    _ < ε := by linarith

theorem rs_integral_at_zero : HasRiemannStieltjesIntegral phi S 0 0 0 := by
  simpa [V_zero] using hasRiemannStieltjesIntegral_V 0 ⟨le_rfl, zero_le_one⟩

theorem rs_integral_at_one : HasRiemannStieltjesIntegral phi S 0 1 1 := by
  simpa [V_one] using hasRiemannStieltjesIntegral_V 1 ⟨zero_le_one, le_rfl⟩


/-! ### Bonus: Zero quadratic variation / finite `p`-variation oscillation summability (`p > 1`) -/

/-- The squared cycle oscillations `(2 / (k + 1))^2` are summable (so `[S] ≡ 0`). -/
theorem summable_osc_sq : Summable (fun k : ℕ => (2 / ((k : ℝ) + 1)) ^ 2) := by
  have h : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hshift := (summable_nat_add_iff 1).mpr h
  have hmul := hshift.mul_left (4 : ℝ)
  refine hmul.congr fun k => ?_
  push_cast
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- For every `p > 1`, the `p`-th powers of the cycle oscillations `(2 / (k + 1))^p` are summable. -/
theorem summable_osc_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => (2 / ((k : ℝ) + 1)) ^ p) := by
  have h : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ p)) :=
    Real.summable_one_div_nat_rpow.mpr hp
  have hshift := (summable_nat_add_iff 1).mpr h
  have hmul := hshift.mul_left ((2 : ℝ) ^ p)
  refine hmul.congr fun k => ?_
  rw [Real.div_rpow (by norm_num) (by positivity)]
  push_cast
  ring

end LukkarinenPakkanen2016
