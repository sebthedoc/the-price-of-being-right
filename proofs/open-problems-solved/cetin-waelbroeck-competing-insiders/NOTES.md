# T2-60 in Lean: notes

`Main.lean` (one file, imports only Mathlib, no `sorry`, no own axioms, nothing assumed from the article). Source checked: Cetin and Waelbroeck, accepted manuscript of the 2023 paper (researchonline.lse.ac.uk, id 120809), eqs. (2.4), (2.5), Def. 2.1, Assumption 5.1, (7.33); preprint arXiv 2003.04425v1 eq. (5.31) says `N >= Psi'` and is refuted by the same example.

## Proved
- `pareto_equilibrium`: V Pareto(alpha) on [1, oo), any alpha > 1, any sigma > 0, N = 1: an equilibrium exists.
- `conjecture_false : ¬ Conjecture733` (witness alpha = 3: N = 1 < lim Psi' = 3/2). The Pareto law is shown to satisfy all hypotheses, including Assumption 5.1 (lower end limit 1/2).
- `no_equilibrium_competition`: 1 < alpha <= 1.0002, any N >= 2, any sigma > 0: no equilibrium.

## Definitions to check (`IsEquilibrium`)
h nondecreasing and non-constant; for y > 0 (y < 0) h(y) = E[V | Y >= y] (Y <= y), Y = N x(V) + Z; x(v) maximises the source's deviation profit for almost every v. Two readings added: the equilibrium is symmetric and x measurable (as in the source), and the expected cost of every order is finite (`integrable_cost`; without it the profit is undefined). The non-existence theorem is relative to this definition.

## Compared with the paper proof ([RESULT.md](../../new-results/order-book-equilibrium/RESULT.md))
No false step found in A1 or B. Differences:
- Schauder-Tychonoff is replaced by Brouwer (proved here; not found in this Mathlib) on grid interpolants plus a limit.
- B states "F is continuous, strictly increasing, F >= 1" without proof; here it is derived from the definition.
- V = 1 has no finite optimal order; this is a null event and does not affect the statement.

## Not formalised
A2 (symmetric tails, Student t); the change of V's scale or location; anything about the set of alpha between 1.0002 and existence for N >= 2; uniqueness; growth of F. The solution of A1 is not shown to be, or not to be, regularly varying: the source's heuristic for (7.33) assumes regular variation, the conjecture as worded does not. The one-insider existence result says nothing about N >= 2.

Not refereed, not read by a person.
