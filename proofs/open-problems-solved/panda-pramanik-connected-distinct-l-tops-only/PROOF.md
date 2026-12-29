# Proof Summary: Connected with Distinct Neighbours Domains Are L-tops-only for m = 3, 4 and n = 2

Source: Abinash Panda, Anup Pramanik, and Ragini Saxena, "Local Strategy-proofness and Dictatorship", arXiv:2507.00913v3 [econ.TH], 11 Oct 2026 (PDF dated 14 Oct 2026).

All statements below are formalized unconditionally in Lean 4 in `PandaPramanik.lean` (exit code 0, zero forbidden tokens, strictly `[propext, Classical.choice, Quot.sound]`).

## Definitions

- A strict preference ordering over `m` alternatives `A` is a bijection `Pref A m := Fin m ≃ A`, with `top hm P` at rank 0 and `prefers P x y` meaning `P.symm x < P.symm y`.
- Two orders `U` and `V` are adjacent (`Adj U V`) if they differ by a single swap of two consecutively ranked alternatives.
- For `P₀ ∈ D`, the top-connected closure `TCC D hm P₀` is the set of orders in `D` reachable from `P₀` by a path of adjacent orders in `D` all sharing the same top alternative `top hm P₀`.
- `D` is minimally rich if every alternative appears as the top of some order in `D`.
- `D` is connected with distinct neighbours (`CDN`) if `D` is connected under `Adj` and, for every `P ∈ D`, its top-connected closure `TCC D hm P` has two neighbours `R₁, R₂ ∈ D` outside it with `top hm R₁ ≠ top hm P`, `top hm R₂ ≠ top hm P`, and `top hm R₁ ≠ top hm R₂`.
- For `n = 2` voters, an scf `f : Pref A m → Pref A m → A` is unanimous if `top hm P₁ = top hm P₂ = a` implies `f P₁ P₂ = a`, locally strategy-proof if neither voter can gain by deviating to an adjacent order in `D`, and tops-only if `f P₁ P₂` depends only on `(top hm P₁, top hm P₂)`. `D` is `LTopsOnly2` if every unanimous and locally strategy-proof scf on `D` is tops-only.

## Adjacent-swap rule

If `U ~ V` differ by swapping consecutively ranked alternatives `(x, y)` with `x >_U y` and `y >_V x`, then local strategy-proofness implies either `f(U) = f(V)` or `(f(U), f(V)) = (x, y)`. In particular, if `z ∉ {x, y}`, then `f(U) = z` if and only if `f(V) = z`.

## Lemma 0 (Top-entry barrier; `lemma0_top_entry_left`, `lemma0_top_entry_right`)

For any domain `D`, any unanimous and locally strategy-proof `f`, any top-connected component `C_a` of top `a`, and any fixed `P₂ ∈ D`, `f(P₁, P₂) = a` if and only if `f(P₁', P₂) = a` for all `P₁, P₁' ∈ C_a`. The symmetric statement holds in the second coordinate.

Proof: Along every edge `U ~ V` in `C_a`, alternative `a` is ranked first in both orders and is therefore not in the swapped pair `{x, y}`. Induct along a path in `C_a`.

## Lemma 1 (Edge-component theorem; `lemma1_edge_component`)

If two distinct top-connected components `C_a` (top `a`) and `C_b` (top `b`, `a ≠ b`) are connected by an edge `Q₁ ~ R₁` with `Q₁ ∈ C_a` and `R₁ ∈ C_b`, then `f` is constant on `C_a × C_b` with value in `{a, b}`.

Proof: The edge `Q₁ ~ R₁` swaps `(a, b)`. For any `Q₂ ∈ C_b`, unanimity gives `f(R₁, Q₂) = b`, so local strategy-proofness forces `f(Q₁, Q₂) ∈ {a, b}`. Along any edge in `C_b`, `b` is not in the swapped pair, so `f(Q₁, ·)` is constant on `C_b` with some value `v ∈ {a, b}`. If `v = a`, Lemma 0 on `C_a` yields `f = a` on `C_a × C_b`. If `v = b`, then `f(Q₁, R₁) = b`, and applying the symmetric argument with voters swapped yields `f(·, R₁) = b` on `C_a`, then Lemma 0 on `C_b` yields `f = b` on `C_a × C_b`.

## Lemma 2 (Two-path / four-cycle theorem; `lemma2_two_path`)

Let `C_a, C_b, C_c, C_d` be four top-connected components with pairwise distinct tops `a, b, c, d` such that both `C_a` and `C_c` have edges to both `C_b` and `C_d`. Then `f` is constant on `C_a × C_c` with value in `{a, c}`.

Proof: By Lemma 1, `f` takes constant values `v_{ab} ∈ {a, b}`, `v_{ad} ∈ {a, d}`, `v_{bc} ∈ {b, c}`, and `v_{dc} ∈ {d, c}` on the four adjacent component products. A four-case analysis on `(v_{bc}, v_{dc})` rules out `(b, c)` and `(c, d)` by Lemma 0 and the adjacent-swap rule, forces `f = a` on `C_a × C_c` in case `(b, d)`, and forces `f = c` on `C_a × C_c` in case `(c, c)`.

## Corollaries (`corollary_m3_n2`, `corollary_m4_n2`)

- For `m = 3, n = 2`: each top alternative has only two orders in the 6-cycle, so every pair of distinct tops is adjacent and `corollary_m3_n2` follows from Lemma 1 (the `MinimallyRich` hypothesis is even unused in the Lean proof).
- For `m = 4, n = 2`: for each top `a`, the 6 orders with top `a` form a 6-cycle whose second-ranked alternatives cycle as `(b, b, d, d, c, c)`. No subset contains two disconnected top-connected components each having at least two distinct second-ranked alternatives, so each top has a unique top-connected component `C_a`. The induced top-adjacency graph on 4 vertices has minimum degree at least 2 (isomorphic to `K_4`, `K_4 - e`, or `C_4`), so every distinct pair `{a, c}` is either adjacent (Lemma 1) or has two common neighbours `{b, d}` (Lemma 2). Unanimity handles the diagonal `C_a × C_a`. Hence `f` is tops-only.

## Scope

Lemmas 0, 1, and 2 hold for arbitrary `m` and any domain `D` (without minimal richness). Together they settle `m = 3` and `m = 4` for `n = 2` voters unconditionally. The general conjecture for `m ≥ 5` with `n = 2` (for example, chordless `C_5` or split-TCC domains) and for `n ≥ 3` voters remains open.
