# Stationary linear equilibria exist in the Sannikov-Skrzypacz trading model with unequal traders

Status: New result, not a solved stated open problem. Existence theorem Lean-checked from equations (15) and (16); checked by a second AI agent; not refereed.

Source: Y. Sannikov and A. Skrzypacz, "Dynamic Trading: Price Inertia and Front-Running", version of 7 December 2016.

In the trading model of Sannikov and Skrzypacz (Dynamic Trading: Price Inertia and Front-Running, version of 7 December 2016), the equations (15) and (16) for a stationary linear equilibrium have a solution with the properties their Proposition 3 asks for, for every number of at least three large traders, all holding costs and every discount rate r > 0. So a stationary linear equilibrium exists. Every trader trades, the price coefficients are negative, and apart from the efficient direction, where holdings are proportional to 1/b_i and nobody trades, holdings revert. The authors say the system cannot in general be solved in closed form and solve examples numerically; we found no general existence result in any public version (the 2023 draft mentioned on the author's page is not posted; SSRN not searched). If the costs take only two values, there is such an equilibrium in which every pair of traders trades (paper proof).

The existence theorem (equations (15) and (16), the signs, the kernel and the eigenvalue conditions, including the never-trade matrices) is checked in Lean 4 with standard axioms only. Proposition 3 of the article, the step from these equations to an equilibrium, is cited, not formalised. The two-cost all-pairs statement is on paper only. Checked by a second AI agent; not refereed.

Page 14 of the article calls Q stable if it has no eigenvalues with positive real parts; by its law of motion (12), dX = Sigma dZ - QX dt - Q^i y dt, the condition needed is the opposite sign, which our solution satisfies (zero eigenvalue along 1/b, all others positive real part).

Not claimed: uniqueness; that all pairs trade with three or more different costs; N = 2; a competitive fringe.

## Files

- [`PROOF.md`](PROOF.md): the proof on paper.
- [`Main.lean`](Main.lean), [`axioms.txt`](axioms.txt): the Lean file and its axiom print.
- [`check.py`](check.py): numerical check, not part of the proof.
