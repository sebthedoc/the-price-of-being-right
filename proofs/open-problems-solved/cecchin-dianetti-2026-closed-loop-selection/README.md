# Problem 248: Do games with many players pick the outcome the potential picks?

**Status:** Part. Edition v53.159.

**Source:** Alekos Cecchin and Jodi Dianetti, Convergence for linear quadratic potential mean field games, arXiv:2602.14842, version 1, introduction: "A natural conjecture can be formulated for the convergence problem for potential MFGs. In that case, the optimizers of the additional control problem are also solutions to the MFG, but there are MFG equilibria which are not optimizers, but just stationary points. The conjecture is that limit points of Nash equilibria are supported on optimizers of the mean field control problem, thus ruling out equilibria which are not optimizers".

*The question.* Many players each sit in one of two states and pay for moving. A theory with a continuum of players can then have several outcomes, one of which minimises a certain function, the potential. Do many real players end up there?

*The answer.* Not in general, when players watch each other and answer each other's moves (closed loop) and there are two states. Here are two games that the continuum theory cannot tell apart. In one, from the starting shares considered, nobody ever moves, however many players there are. In the other, when there are many players the crowd goes to the minimiser, ending with a quarter of its starting share in state 1. The difference is a charge that depends only on what the others do: it cancels in the continuum theory, but it changes how a player's move is answered. Both outcomes come from the unique Markov perfect equilibrium of the game with finitely many players. This contradicts the quoted sentence as worded for closed-loop play between two states. The sentence stands in an introduction, not as a numbered conjecture, and the authors' theorems, which concern open-loop play, are not affected.

The authors call a game potential when its data are derivatives of functions with respect to the measure. Such a derivative is usually fixed only up to a function of the measure, and then both games qualify. If it is normalised to average zero, the first game does not qualify; for one explicit normalised cost, with shares of about two in a hundred thousand in state 1, the many players again fail to go to the minimiser.

*What it does not say.* Nothing about open-loop play, diffusions, more than two states, or random switching and other noise: the games here have none. The open-loop conjecture of Daudin, Jackson and Seeger for diffusions (arXiv:2612.15559) is not touched. For the two-state games with symmetric costs studied by Cecchin, Dai Pra, Fischer and Pelino (arXiv:1810.05492) the minimiser is selected.

*Lean.* Lean checks the pair of games for one smooth cost and every starting share between 32 and 60 percent (both paths are equilibria of the continuum theory of either game, one of them is the only minimiser, one game does not move from a start above the threshold for every number of players, and the other converges to the minimiser at each date as the number grows), and the normalised case. In Lean a player's value is the solution of the backward equation and the distribution of the states the solution of the forward equation; neither is shown to be an expectation over a random process. More general costs, random independent starting states and uniform convergence over time are on paper only. The file is [Main.lean](Main.lean); the proofs, including the parts on paper only, are in [PROOF.md](PROOF.md).

*What was known before.* That a finite number of players can behave differently from a continuum because single moves are seen is well known. A common charge that leaves the continuum theory unchanged was used by M. R. Livesay (thesis, University of Illinois, 2018, section 4.3), who notes that the continuum outcomes stay the same. We found no earlier statement that it changes which outcome many players reach. The search, on 28 December 2026, was not exhaustive.

## Files

- [`PROOF.md`](PROOF.md)
- [`Main.lean`](Main.lean)
- [`axioms.txt`](axioms.txt)
