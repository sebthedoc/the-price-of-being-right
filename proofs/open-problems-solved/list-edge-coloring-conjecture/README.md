# list-edge-coloring-conjecture

Unconditional new infinite family for the List Edge-Coloring Conjecture (Vizing 1976; Bollobas-Harris 1985; Galvin 1995, JCTB 63(1), 153-158) and its stronger online edge-paintability and Alon-Tarsi line-graph forms.

- Problem number: 299 (`part`, `math.CO`, Sig 5/5)
- Edition: `v53.235` (30 December 2026, 00:27 UTC)
- Audit: `swarm6/gate/list-edge-coloring/GATE.md` (verdict `PASS`, ledger `V-11346`)
- Formalization status: analytic proofs audited line by line, exact integer and exact cyclotomic-polynomial `Z[omega_p][x_0, ..., x_{p-1}]` verification (zero floating point), and full `G_3` / `G_5` one-factorization and Quantitative Combinatorial Nullstellensatz enumeration; no Lean 4 formalization in this folder yet.

## Result

For every odd prime `p`, let `G_p` be the simple `(p + 1)`-regular graph on `2p` vertices

```
G_p = (C_p disjoint union C_p) union (K_{p,p} - M_0),
```

where each `C_p` is a cycle of step 1 on a copy of `F_p`, and `M_0 = {{(x, 0), (x, 1)} : x in F_p}`. Then `G_p` is Class 1 and satisfies

```
AT(L(G_p)) = chi'_P(G_p) = chi'_l(G_p) = chi'(G_p) = p + 1.
```

The proof combines two self-contained parts:

- `PROOF_REDUCTION.md`: proves `G_p` is Class 1, reduces `AT(L(G_p)) <= p + 1` via the Alon-Tarsi / Schauz line-graph Nullstellensatz framework to the signed one-factorization count `S(G_p) != 0`, and proves via weighted Burnside under the diagonal translation `tau(x, i) = ((x + 1) mod p, i)` that `S(G_p) = T(G_p) = -2 * Omega_p (mod p)`, where `Omega_p = W(1, 1)` is the signed sum of partial orthomorphisms on `F_p \ {0, 1}`. Also proves the elementary lemma `Phi_p^{(0)} = -1 (mod p)` and the codimension-2 circulant minor identity on the hyperplane `sum x_d = 0`.
- `PROOF_OMEGA.md`: proves Theorem 1 unconditionally for every odd prime `p` via a six-step argument using the circulant matrix `C(x)` over `C[x_0, ..., x_{p-1}]`, Jacobi's complementary minor theorem, discrete Fourier diagonalization, cyclic-shift vanishing (`A_{k, l} = 0` for `k + l != 0 mod p`), `Gal(Q(omega) / Q)` invariance (`A_{k, p - k} = A in Z`), character sums giving `W(1, b) = 0` over `Z` for `2 <= b <= p - 2`, `W(1, p - 1) = W(1, 1) = Omega_p`, and `A = 2 p Omega_p`, and finally permanent expansion `A = N(0) - N(1)` with a free additive `F_p` action (`p | N(0)`) and Wilson's theorem proving `Omega_p = (p - 1)/2 (mod p)` and hence `S(G_p) = -2 * Omega_p = 1 (mod p)`.

## Scope and Verification Highlights

- At the single base prime `p = 3`, `C_3 = K_3`, so `G_3 = G_{{1, 2}}` is isomorphic to the regular octahedron `K_{2,2,2}` (covered by Ellingham-Goddyn 1996 and Jafari's `G_D` family, arXiv:2608.22895v2). For every odd prime `p >= 5`, `G_p` has clique number `omega(G_p) = 4 < p <= omega(G_D)`, contains `K_{3,3}` and vertex-disjoint odd cycles, and lies strictly outside Jafari's `G_D` and `H_E` families, Galvin (1995), Ellingham-Goddyn (1996), Plantholt (1999), and Peterson-Woodall (1999).
- Independent verification in `GATE.md` confirmed `G_3` (`S(G_3) = -2`, `[prod x_e^3] P_{L(G_3)} = -48 = 4! * (-2)`), full enumeration of `G_5` (144 perfect matchings, 3,856 unordered 1-factorizations, `S(G_5) = +416 = 1 mod 5`, `T(G_5) = +6 = 1 mod 5`, and `[prod x_e^5] P_{L(G_5)} = +299,520 = 6! * 416 != 0` over all 2,776,320 proper 6-edge-colorings), exact `W(1, b)` and `Omega_p` for `p = 3, 5, 7, 11, 13, 17` (`Omega_{17} = -335,997`, `|B(1, 1)| = 56,397,321`, `W(1, 2..8) = 0`), exact `S(F_p)` counts `N(0), N(1)` for `p = 3, 5, 7, 11, 13`, and exact symbolic multivariate polynomial identities over `Z[omega_p][x_0, ..., x_{p-1}]` for `p = 3, 5, 7`.
- The general List Edge-Coloring Conjecture remains open (including `K_{50}` among even complete graphs).

## What Remains Open

- The general List Edge-Coloring Conjecture `chi'_l(G) = chi'(G)` for all loopless multigraphs `G`.
- Even complete graphs starting at `K_{50}` (open even orders below 150: 50, 56, 64, 76, 92, 116, 120, 124, 144).
- A Lean 4 formalization of Theorem 1 and Corollary 2.

## Files

- `PROOF_REDUCTION.md`: public copy of `.rct-incoming/hunter-m5-list-edge-coloring/REPORT.md` (SHA-256 `ab4cd09bc15333815dab6cedca25adb1b12e97cda276431e719fbb0190be1e7e`), annotated with the two non-blocking audit notes from `GATE.md`.
- `PROOF_OMEGA.md`: public copy of `.rct-incoming/hunter-m5-list-edge-omega-p/REPORT.md` (SHA-256 `e722fab0fd024c880ba5464d1dc77846cb182f381d944c51f7a9bc11c2086f9c`), annotated with the `p = 3` scope note from `GATE.md`.

Companion package: [github.com/sebthedoc/list-edge-coloring-gp](https://github.com/sebthedoc/list-edge-coloring-gp) (Zenodo DOI [10.5281/zenodo.25774111](https://doi.org/10.5281/zenodo.25774111)).
