# Release notes: v53.235

Date: 30 December 2026, 00:27 UTC

## Summary

Edition v53.235 adds Problem 299 (`list-edge-coloring-conjecture`, status `part`, `math.CO`, Sig 5/5): an unconditional new infinite family for the List Edge-Coloring Conjecture (Vizing 1976; Bollobas and Harris 1985; Galvin 1995, J. Combin. Theory Ser. B 63(1), 153-158) and its stronger online edge-paintability and Alon-Tarsi line-graph forms.

- For every odd prime `p`, let `G_p = (C_p disjoint union C_p) union (K_{p,p} - M_0)` be the simple `(p + 1)`-regular two-layer graph on `2p` vertices. Then `G_p` is Class 1 and satisfies `AT(L(G_p)) = chi'_P(G_p) = chi'_l(G_p) = chi'(G_p) = p + 1`.
- Reduction (`PROOF_REDUCTION.md`): constructs an explicit Class 1 one-factorization witness, applies the Alon-Tarsi (1992) and Schauz (2009/2010) line-graph Combinatorial Nullstellensatz framework, and proves by weighted Burnside under `tau(x, i) = ((x + 1) mod p, i)` that `S(G_p) = T(G_p) = -2 * Omega_p (mod p)`. Includes the elementary lemma `Phi_p^{(0)} = -1 (mod p)` and the codimension-2 circulant minor identity on the hyperplane `sum x_d = 0`.
- Theorem 1 and Corollary 2 (`PROOF_OMEGA.md`): proves unconditionally for every odd prime `p` that `W(1, b) = 0` over `Z` for `2 <= b <= p - 2`, `W(1, p - 1) = W(1, 1) = Omega_p`, and `Omega_p = (p - 1)/2 (mod p)` via Leibniz squarefree extraction, unitary DFT diagonalization of the circulant `C(x)` with Jacobi complementary minors, cyclic-shift vanishing (`A_{k, l} = 0` for `k + l != 0 mod p`), `Gal(Q(omega) / Q)` invariance (`A_{k, p - k} = A in Z`), character sums yielding `A = 2 p Omega_p`, permanent expansion `A = N(0) - N(1)` with a free additive `F_p` action (`p | N(0)`), and Wilson's theorem. Consequently `S(G_p) = 1 (mod p)` is nonzero over `Z`.
- Scope and prior work: at the single base prime `p = 3`, `C_3 = K_3` so `G_3` coincides with the regular octahedron `K_{2,2,2}` (covered by Ellingham-Goddyn 1996 and Jafari's `G_D` family, arXiv:2608.22895v2). For every odd prime `p >= 5`, `G_p` has clique number `omega(G_p) = 4 < p <= omega(G_D)`, contains `K_{3,3}` and vertex-disjoint odd cycles, so it is outside Jafari's `G_D` family (corrected in v53.240: p = 5 was already covered by Schauz's computation, arXiv:1705.00484). The general List Edge-Coloring Conjecture remains open (including `K_{50}` among even complete graphs).

## Verification and Counts

- Independent gate audit: `swarm6/gate/list-edge-coloring/GATE.md` (verdict `PASS`, ledger `V-11346`).
- Non-blocking audit note: in Section 3.2 Step 1 of `PROOF_REDUCTION.md`, `tau` reverses 2 internal cycle edges per layer (`{0, p - 1}` and `{p - 2, p - 1}`) and 0 cross edges, so `iota_{G_p}(tau) = 4` (still even, so `(-1)^4 = +1` and sign invariance holds unchanged).
- Computational checks include `G_3` (`S(G_3) = -2`, `[prod x_e^3] P_{L(G_3)} = -48`), full enumeration of `G_5` (144 perfect matchings, 3,856 unordered 1-factorizations, `S(G_5) = +416 = 1 mod 5`, `T(G_5) = +6 = 1 mod 5`, and `[prod x_e^5] P_{L(G_5)} = +299,520 = 6! * 416` over all 2,776,320 proper 6-edge-colorings), exact `W(1, b)` and `Omega_p` for `p = 3, 5, 7, 11, 13, 17` (`Omega_{17} = -335,997`, `|B(1, 1)| = 56,397,321`, `W(1, 2..8) = 0`), exact `S(F_p)` counts `N(0), N(1)` for `p = 3, 5, 7, 11, 13`, and exact `Z[omega_p][x_0, ..., x_{p-1}]` identities for `p = 3, 5, 7`.
- Updated counts: 288 entries = 285 solved (194 whole, 91 part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

## Links

- [Problem 299 page](https://sebthedoc.github.io/the-price-of-being-right/solved/list-edge-coloring-conjecture.html)
- [PROOF_REDUCTION.md](../proofs/open-problems-solved/list-edge-coloring-conjecture/PROOF_REDUCTION.md)
- [PROOF_OMEGA.md](../proofs/open-problems-solved/list-edge-coloring-conjecture/PROOF_OMEGA.md)
- [README.md](../proofs/open-problems-solved/list-edge-coloring-conjecture/README.md)
