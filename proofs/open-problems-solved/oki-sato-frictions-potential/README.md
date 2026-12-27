# Oki and Sato (2026), Problem 6.2 (with convex hull): negative answer

Lean 4.36 + Mathlib formalizations accompanying the **negative answer** to Section 6, Problem 6.2 of Taihei Oki and Ryosuke Sato, *"Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis"*, `arXiv:2604.10563v3` (22 September 2026, accepted at EC'26), pp. 22-23, **with the convex hull included in condition (i)**.

- **Status:** Whole (negative answer). Even with the convex hull in (i), no polyhedral convex function `L : R_+^M -> R_+` and positive direction map `d : R_+^M -> R_{++}^M` exist, even without assuming continuity of `d`, non-negativity of `L`, or condition (ii).
- **Files:**
  - `Main_r2.lean` (**Round 2, upgraded continuous `R x R` Mathlib disproof**, commit `808a3aca4`, 895 lines, 41,014 bytes, Lean 4.36.0 + Mathlib, exit 0, 0 errors, 0 warnings, zero `sorry`, `admit`, `native_decide`, or custom axioms). Header comment cites Lean 4.37.1 (from a second machine); the independent check verified clean compilation on Lean 4.36.0.
  - `Main.lean` (Round 1, 423 lines, pure Lean 4.36, zero Mathlib, retained for reference: verifies finite/rational market properties and cleared-denominator 2-row Farkas algebra).
- **Axioms (`Main_r2.lean`):**
  - `non_separable_det`, `non_separable`, `eq_at_10_10`: no axioms.
  - `demand_on_W`, `demand_on_C1`, `demand_on_C2`, `farkas_core`, `no_polyhedral_potential_with_hull`: `[propext, Quot.sound]`.
  - `v1_valid`, `v2_valid`, `v3_valid`, `min_eq_price_10_10`, `Continuous.eq_at_10_10_R`, `Continuous.min_eq_price_10_10_R`, `Continuous.excessSupplyR_on_W`, `Continuous.excessSupplyR_on_C1`, `Continuous.excessSupplyR_on_C2`, `Continuous.single_affine_piece_on_W`, `Continuous.no_polyhedral_potential_with_hull_real`: `[propext, Classical.choice, Quot.sound]`.

## Counterexample

On `M = {1, 2}`, supply `s = (1, 1)`, and buyers `N = {1, 2, 3}`:

- `v1`: `(0,0) -> 0`, `(1,0) -> 10`, `(0,1) -> 12`, `(1,1) -> 13`
- `v2`: `(0,0) -> 0`, `(1,0) -> 12`, `(0,1) -> 10`, `(1,1) -> 13`
- `v3`: `(0,0) -> 0`, `(1,0) -> 10`, `(0,1) -> 10`, `(1,1) -> 15`
- Linear payment functions: `q11(p1) = p1`, `q12(p2) = 2*p2`, `q21(p1) = 2*p1`, `q22(p2) = p2`, `q31(p1) = p1`, `q32(p2) = p2` (non-separable since `det [[1, 2], [2, 1]] = -3 != 0`).

The minimum equilibrium price is `(10, 10)`. On the open triangle `W = int conv{(2,2), (3, 5/2), (5/2, 3)}` strictly inside `(2, 3)^2` and strictly below `(10, 10)`, the excess supply is the singleton `{(-1, -1)}`. Along the two open edges `C1 = ((2,2), (3, 5/2))` (tangent `(2, 1)`) and `C2 = ((2,2), (5/2, 3))` (tangent `(1, 2)`), the excess supplies are `{(-1, -1), (0, -2)}` and `{(-2, 0), (-1, -1)}`.

## What `Main_r2.lean` verifies over continuous `R x R`

1. Market validity (`v1_valid` to `v3_valid`): normalization, monotonicity, and `M^natural`-concavity on `[0, (1, 1)]_Z`.
2. Non-separability (`non_separable_det`, `non_separable`): `det [[1, 2], [2, 1]] = -3`.
3. Minimum equilibrium price over all of `R^2` (`Continuous.eq_at_10_10_R`, `Continuous.min_eq_price_10_10_R`): `(0, 0) in E(10, 10)` and every equilibrium price `p in R^2` satisfies `10 <= p1` and `10 <= p2`.
4. Exact continuous excess supply sets (`Continuous.excessSupplyR_on_W`, `Continuous.excessSupplyR_on_C1`, `Continuous.excessSupplyR_on_C2`).
5. Single affine piece on `W_open` (`Continuous.single_affine_piece_on_W`): using `ConnectedSpace (Set.Icc 0 1)` and clopenness along segments from `(5/2, 5/2)`, singleton subdifferential on `W_open` forces one affine piece to equal `L` on `W_open` and by `closure_minimal` on its closure.
6. Main impossibility theorem (`Continuous.no_polyhedral_potential_with_hull_real`): no finite-max polyhedral convex function `L(p) = max_{k in Fin K} (<g_k, p> + c_k)` (`K >= 1`) and no arbitrary positive direction map `d : R^2 -> R^2` (`0 < (d p).1`, `0 < (d p).2` on `[0, 10]^2`) satisfy `subdiffOn L box10 p = d_p^{-1} o conv(E(p))` on `[0, 10]^2`. Uses Mathlib's `convexHull_pair` at `(5/2, 9/4)` in `C1` and `(9/4, 5/2)` in `C2`, proves tangent orthogonality along `(2, 1)` and `(1, 2)`, derives `2a - b <= 0`, `-a + 2b <= 0`, and `b > 0`, and closes by `linarith`. No continuity, smoothness, or constancy of `d`, and no non-negativity `L >= 0`, is assumed.

## What remains outside Lean

- Non-polyhedral / smooth convex potentials `L` are outside Problem 6.2 as printed (which asks for a polyhedral convex `L`). An exact rational cyclic-monotonicity Farkas sweep (`oki_r2.py`, 2,072 instances, 19,795 cycles, 174 skipped, 0 max-iters, 0 hits) provides empirical evidence only, not a formal proof; the non-polyhedral case remains open.
- Payment functions `q_{ij}(p_j) = s_{ij} p_j` are hardcoded in `utilR` rather than packaged in a general `Market` record; their continuity, monotonicity, piecewise linearity, `q_{ij}(0) = 0`, and price-reach condition `q_{ij}(10) >= v_i(chi_j)` hold by inspection.
- `isPolyhedralMax` holds on all of `R^2` and `hsub` uses `subdiffOn L box10 p`, evaluated only strictly in the interior `(2, 3)^2` of `[0, 10]^2`, where `subdiffOn` agrees with the unrestricted subdifferential on `R_+^2` and `R^2` by standard convexity.
