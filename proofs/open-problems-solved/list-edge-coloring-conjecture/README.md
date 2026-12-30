# list-edge-coloring-conjecture

Unconditional new infinite family for the List Edge-Coloring Conjecture (Vizing 1976; Bollobas-Harris 1985; Galvin 1995, JCTB 63(1), 153-158) and its stronger online edge-paintability and Alon-Tarsi line-graph forms.

- Problem number: 299 (`part`, `math.CO`, Sig 5/5)
- Edition: `v53.235` (30 December 2026); Lean file and corrections in `v53.240`
- Audit: `swarm6/gate/list-edge-coloring/GATE.md` (verdict `PASS`, ledger `V-11346`)
- Formalization status: proved in Lean 4 (`ListEdge.lean`, see `STATEMENT.md`); the Pfaffian-sign identity of the written report is not checked in Lean.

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

- Lean 4 with Mathlib v4.36.0 checks that for every odd prime p the graph G_p = (C_p ⊔ C_p) ∪ (K_{p,p} − M_0) is (p+1)-regular on 2p vertices and satisfies AT(L(G_p)) = χ'_P(G_p) = χ'_l(G_p) = χ'(G_p) = p+1, and that W(1,b) = 0 for 2 ≤ b ≤ p−2, W(1,p−1) = W(1,1) = Ω_p and Ω_p ≡ (p−1)/2 (mod p); the proof uses only the axioms propext, Classical.choice and Quot.sound. For the colouring result Lean uses its own vertex-sign argument and does not check the paper's Pfaffian-sign identity S(G_p) ≡ −2Ω_p (mod p). The cases p = 3 and p = 5 were already covered by Schauz's computation on graphs with at most 10 vertices; the general List Edge-Coloring Conjecture is not settled.
- Prior work: U. Schauz, arXiv:1705.00484 (2017), ran the sign-sum test on all regular graphs with at most 10 vertices, so G_3 (6 vertices) and G_5 (10 vertices) were already covered by that computation (our gate's reading of the paper and its own sum; the program was not rerun). The first case not covered by it is p = 7. What is new here is the uniform statement for every odd prime; we found no earlier proof of it (arXiv, Zenodo, DataCite, GitHub and web searches, 30 December 2026; not exhaustive).
- Independent verification in `GATE.md` confirmed `G_3` (`S(G_3) = -2`, `[prod x_e^3] P_{L(G_3)} = -48 = 4! * (-2)`), full enumeration of `G_5` (144 perfect matchings, 3,856 unordered 1-factorizations, `S(G_5) = +416 = 1 mod 5`, `T(G_5) = +6 = 1 mod 5`, and `[prod x_e^5] P_{L(G_5)} = +299,520 = 6! * 416 != 0` over all 2,776,320 proper 6-edge-colorings), exact `W(1, b)` and `Omega_p` for `p = 3, 5, 7, 11, 13, 17` (`Omega_{17} = -335,997`, `|B(1, 1)| = 56,397,321`, `W(1, 2..8) = 0`), exact `S(F_p)` counts `N(0), N(1)` for `p = 3, 5, 7, 11, 13`, and exact symbolic multivariate polynomial identities over `Z[omega_p][x_0, ..., x_{p-1}]` for `p = 3, 5, 7`.
- The general List Edge-Coloring Conjecture remains open (including `K_{50}` among even complete graphs).

## What Remains Open

- The general List Edge-Coloring Conjecture `chi'_l(G) = chi'(G)` for all loopless multigraphs `G`.
- Even complete graphs starting at `K_{50}` (open even orders below 150: 50, 56, 64, 76, 92, 116, 120, 124, 144).

## Files

- `ListEdge.lean` (imports Mathlib only) and `STATEMENT.md`.
- `PROOF_REDUCTION.md`: the written reduction, as in the companion package, with a prior-work note.
- `PROOF_OMEGA.md`: written proof of Theorem 1 and Corollary 2.

Companion package: [github.com/sebthedoc/list-edge-coloring-gp](https://github.com/sebthedoc/list-edge-coloring-gp) (Zenodo DOI [10.5281/zenodo.25774111](https://doi.org/10.5281/zenodo.25774111)).
