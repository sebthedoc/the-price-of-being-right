# Problem 238: Does a limit order book with fat-tailed values need enough competing insiders to have an equilibrium?

**Source:** U. Çetin and H. Waelbroeck, Frontiers of Mathematical Finance 2(1), 2023, eq. (7.33); arXiv:2003.04425v1, eq. (5.31).

**Status:** Whole. Edition v53.121.

## Answer

No. A single insider can have an equilibrium where the conjecture says none exists.

Cetin and Waelbroeck conjectured (published version, eq. (7.33); preprint eq. (5.31), with 'at least') that in their one-period limit order book an equilibrium with unbounded values can exist only if the number N of insiders exceeds the limit of the derivative of E[V | V > x], unless that limit is 1. This is false. With values Pareto(alpha) on [1, infinity) and one insider an equilibrium exists for every alpha > 1 and every noise volume, although the limit is alpha/(alpha - 1) > 1 = N (for example alpha = 3: limit 3/2). Lean 4 checks this, including that the Pareto law meets the article's Assumption 5.1, with standard axioms only. Lean also checks that for 1 < alpha <= 1.0002 there is no equilibrium with two or more insiders.

The authors reach their condition by a formal calculation that assumes the marginal cost function F to be regularly varying. The conjecture as they state it does not assume this, and we have not determined whether F in our equilibrium is regularly varying. So the stated conjecture is disproved; their calculation for regularly varying F is not examined. Lean encodes an equilibrium as symmetric, with a measurable order rule and finite expected cost of every order.

## Further results, not Lean

The following is not part of the Lean-checked answer. With one insider, a paper proof also covers symmetric atomless values with tails of order v^(-alpha), alpha > 1, which includes Student t. Two or more insiders (computer-assisted, not Lean). Values Pareto on [1, infinity) with tail index alpha, N insiders. (1) With N = 2 an equilibrium exists for every alpha >= 1.84. For alpha between 1.84 and 2 the number of insiders does not exceed alpha/(alpha - 1), where the conjecture rules an equilibrium out: the conjecture also fails with competition between insiders. (2) For every N >= 2 an equilibrium exists for every alpha >= 2.2. (3) At alpha = 1.5 there is no equilibrium for any N >= 2, although alpha/(alpha - 1) = 3: many insiders do not restore it. The statements rest on a paper argument (monotone envelope and Schauder for existence, iterated two-sided bounds for non-existence) and on finite computations: kernel weights in ball arithmetic, sums in double precision with error margins. They are not formalised in Lean, not refereed; checked by a second AI agent with independently written code. Numerics, not proof, put the critical tail index near 1.80 for N = 2 and near 2.07 for large N; which tail indices admit an equilibrium remains open. [Proofs and certificates](../../new-results/order-book-equilibrium/README.md). Which tail indices admit an equilibrium with two or more insiders remains open.

## Status

Not refereed; checked by a second AI reviewer. We found no earlier proof or counterexample (Zenodo, arXiv, HAL, Crossref, hexagonmath.org, 28 December 2026); the later SSRN revision of the article was not read.

## Files

- [`Main.lean`](Main.lean): the theorems in Lean (`OrderBook.conjecture_false`, `OrderBook.pareto_equilibrium`, `OrderBook.no_equilibrium_competition`).
- [`NOTES.md`](NOTES.md): definitions and what is not formalised.
- [`axioms.txt`](axioms.txt): the axiom print.
