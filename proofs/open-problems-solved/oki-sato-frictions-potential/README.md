# Oki and Sato (2026), Problem 6.2 (with convex hull): negative answer

Standalone pure Lean 4.36 formalization (zero Mathlib) accompanying the **negative answer** to Section 6, Problem 6.2 of Taihei Oki and Ryosuke Sato, *"Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis"*, `arXiv:2604.10563v3` (22 September 2026, accepted at EC'26), pp. 22-23, **with the convex hull included in condition (i)**.

- **Status:** Whole (negative answer). Even with the convex hull in (i), no polyhedral convex function `L : R_+^M -> R_+` and positive direction map `d : R_+^M -> R_{++}^M` exist, even without assuming continuity of `d`, non-negativity of `L`, or condition (ii).
- **File:** `Main.lean` (423 lines, pure Lean 4.36, zero Mathlib, exit 0, 0 errors, zero `sorry`, `admit`, `native_decide`, or custom axioms).
- **Axioms:**
  - `non_separable_det`, `non_separable`, `eq_at_10_10`: no axioms.
  - `farkas_core`, `no_polyhedral_potential_with_hull`: `[propext, Quot.sound]`.
  - `v1_valid`, `v2_valid`, `v3_valid`, `min_eq_price_10_10`, `demand_on_W`, `demand_on_C1`, `demand_on_C2`, `witness_interior_W`, `witness_mid_C1`, `witness_mid_C2`: `[propext, Classical.choice, Quot.sound]`.

## Counterexample

On `M = {1, 2}`, supply `s = (1, 1)`, and buyers `N = {1, 2, 3}`:

- `v1`: `(0,0) -> 0`, `(1,0) -> 10`, `(0,1) -> 12`, `(1,1) -> 13`
- `v2`: `(0,0) -> 0`, `(1,0) -> 12`, `(0,1) -> 10`, `(1,1) -> 13`
- `v3`: `(0,0) -> 0`, `(1,0) -> 10`, `(0,1) -> 10`, `(1,1) -> 15`
- Linear payment functions: `q11(p1) = p1`, `q12(p2) = 2*p2`, `q21(p1) = 2*p1`, `q22(p2) = p2`, `q31(p1) = p1`, `q32(p2) = p2` (non-separable since `det [[1, 2], [2, 1]] = -3 != 0`).

The minimum equilibrium price is `(10, 10)`. On the open triangle `W = int conv{(2,2), (3, 5/2), (5/2, 3)}` strictly inside `(2, 3)^2` and strictly below `(10, 10)`, the excess demand is the singleton `{(-1, -1)}`. Along the two open edges `C1 = ((2,2), (3, 5/2))` (tangent `(2, 1)`) and `C2 = ((2,2), (5/2, 3))` (tangent `(1, 2)`), the excess demands are `{(-1, -1), (0, -2)}` and `{(-2, 0), (-1, -1)}`.

## Lean vs. paper split

- **Verified in pure Lean 4.36 (`Main.lean`):** normalization, monotonicity, and `M^natural`-concavity of `v1, v2, v3` (`v1_valid` to `v3_valid`), non-separability (`non_separable_det`, `non_separable`), equilibrium and minimality of `(10, 10)` over all rational prices (`eq_at_10_10`, `min_eq_price_10_10`), exact demand sets on `W`, `C1`, and `C2` (`demand_on_W`, `demand_on_C1`, `demand_on_C2`) plus explicit rational witnesses (`witness_interior_W`, `witness_mid_C1`, `witness_mid_C2`), and the cleared-denominator 2-row Farkas contradiction (`farkas_core`, `no_polyhedral_potential_with_hull`: `1*(2a - b) + 2*(-a + 2b) = 3b <= 0`, contradicting `b > 0`).
- **Proved on paper:** the real-analysis bridge showing that a polyhedral convex function `L` with singleton subdifferential on the connected open triangle `W` is affine on `W` (and by continuity on its closure) with a single gradient `g = (-a, -b)`, that two-sided perturbation along `C1` and `C2` forces subgradient orthogonality to the tangents `(2, 1)` and `(1, 2)`, and the extension of the linear demand and equilibrium inequalities from rational to real prices.
