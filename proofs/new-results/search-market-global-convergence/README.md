# Search markets with a common pool of buyers have one steady state, and every starting point leads to it

New result; not an entry of the list of solved open problems. Edition v53.125.

Source: D. Duffie, N. Garleanu and L. H. Pedersen (one asset); A.-S. Belanger, G. Giroux and M. Moisan-Poisson, arXiv:1308.2957; A.-S. Belanger and N. Ndoune, arXiv:1411.7991; arXiv:1806.01924, Theorem 3.1 and Lemma C.1.

In the search market with several assets and one common pool of buyers (Duffie, Garleanu and Pedersen for one asset; Belanger and coauthors for several), there is exactly one steady state and every starting point leads to it, for all parameters.

Lean checks this for the standard matching rate lambda x y, taking existence of solutions as given by standard theory. More general matching rates, including dealers, are proved on paper only. Local stability for several assets was stated in arXiv:1806.01924 (Theorem 3.1); the statement is true, but its printed proof rests on Lemma C.1, which is false (a three-asset counterexample is given). The result here is global.

No earlier global proof found (arXiv, HAL, hexagonmath and a further search, 28 December 2026; a limited search). Checked by a second AI agent; not refereed.

## Files

- [PROOF.md](PROOF.md): the paper proof, with the general matching rates and the counterexample to Lemma C.1.
- [SearchMarket.lean](SearchMarket.lean): `SearchMarket.global_convergence`, `SearchMarket.invariant`, `SearchMarket.V_deriv` (standard axioms only).
- [check.py](check.py): exact check of the counterexample's steady state.
