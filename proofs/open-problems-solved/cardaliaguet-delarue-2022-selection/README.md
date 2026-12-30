# Problem 252: Do games with many players select the cheapest outcome when there are three or more states?

**Status:** Answered earlier by Ji Ho Bae (for three states). Edition v53.183.

*Answered earlier.* Ji Ho Bae, "C73-27: exact finite-player selection of a nonminimizing potential equilibrium", manuscript dated 10 October 2026 ([github.com/jbaelaw/finite-state-mfg-nonminimizing-selection](https://github.com/jbaelaw/finite-state-mfg-nonminimizing-selection)), gives a three-state potential game with smooth costs that are nonnegative and zero in one state, with exact Markov-perfect equilibria for every number of players whose empirical paths converge to a constant mean field equilibrium that does not minimise the control problem, and names section 4.3 of the survey. That answers the question as the survey puts it for three states, on the same reading of the finite game. The manuscript is not peer reviewed; we have read it and found no gap in the argument. Our answer came later, on 29 December 2026, and our search had missed it. The manuscript does not treat costs with average zero over the states, or numbers of states other than three. Merging its two states with equal costs gives a two-state example (our observation, not stated there). What this page adds is examples for every number of states from two upwards, including the average-zero version, with Lean checks as described below.

**Source:** Pierre Cardaliaguet and François Delarue, Selected topics in mean field games, Proceedings of the International Congress of Mathematicians 2022, section 4.3, page 3691. They ask whether the solutions that are selected by taking the large-N limit in the finite game are also minimisers of the control problem. For two states they write "The answer is yes." and continue: "The same result remains open when |E| ≥ 3."

*The question.* In a potential game the whole crowd has a single group-wide score, and a continuum theory can have several outcomes, one of which has the best score. Do many real players end up there?

*The answer.* Not in general, for any number d of states from two upwards. The survey does not write out the finite game for a finite state space, so this rests on our reading of it: each of the N players sees the state of all players, pays for switching effort, and pays a final cost that depends on the player's own state and on the shares of the other players. A potential fixes such a cost only up to a term that is the same in all states, and the finite game does notice that term. For the version with average zero over the states, there is a potential cost, analytic and steep, for which, when at least half of the players start in state 0, the best outcome keeps at least 44 percent of that starting share there, while for all large numbers of players the game empties that state to below 30 percent of its starting share by the middle of the time span, with probability close to one. For the other natural version, where the cost is zero in all states but one, a different and moderate cost does the opposite: the best outcome empties state 0 almost completely, while in the game at least 37 percent of all players stay there with probability at least 0.999, when at least four in five started there and there are more than a million players. In both cases the players' incentives to switch also stay away from what the best outcome predicts.

*Two states.* The survey's "The answer is yes." follows a mention of results proved for particular games and may be meant only for those. Those results (Cecchin, Dai Pra, Fischer and Pelino, arXiv:1810.05492; Bayraktar and Zhang, arXiv:1908.06207; Delarue and Foguen Tchuendom, arXiv:1808.09137) are not contradicted. Read as a statement about every potential two-state game, the sentence is too broad. Problem 248 reaches the same conclusion with different games.

*What it does not say.* Nothing about open-loop play, diffusions or common noise; the open-loop conjecture of Daudin, Jackson and Seeger (arXiv:2612.15559) is not touched. No limit of the finite game is identified. The first cost is very steep and grows with the number of states, and the states other than 0 play identical roles, so the example is in essence a two-state one. The two versions of the cost are treated with two different costs.

*Lean.* For the first cost Lean checks that the equilibrium equations of the finite game have exactly one solution, the stated bounds on the players' values, the minimising share of the control problem and its derivative, and the probability bound on the players' share at each time in the second half. For the second cost it checks existence and uniqueness of the solution, the share that stays, the least cost, that the minimising paths end with almost nobody in state 0, and the value bounds. On paper only: that solutions of the equilibrium equations are exactly the equilibria of the game, that the equations for the probabilities give the law of the players' states, and a few uniqueness and exactness statements listed in the proof. The main statements are in [MZFINAL.lean](MZFINAL.lean) (theorem MZ.main) and [THMB.lean](THMB.lean) (theorem COUNT.theoremB); the proofs are in [PROOF.md](PROOF.md). The work was done and checked by AI agents and a proof assistant. No human expert has reviewed it.

*What was known before.* For two states, finite games were proved to select the minimiser for particular linear symmetric costs (the works above). That a finite number of players can behave differently from a continuum is well known. The failure with three states was shown before us by Bae, as said above; our search of 29 December 2026 missed that manuscript and was not exhaustive. M. Livesay's thesis (University of Illinois, 2018) on related two-state games could not be read and was not checked. If you know an earlier answer, please tell us with the exact reference.

## Files

- [`PROOF.md`](PROOF.md)
- [`MZFINAL.lean`](MZFINAL.lean)
- [`THMB.lean`](THMB.lean)
- [`BARRIER.lean`](BARRIER.lean)
- [`COUNT.lean`](COUNT.lean)
- [`COUNTJOIN.lean`](COUNTJOIN.lean)
- [`EXIT.lean`](EXIT.lean)
- [`EXITD.lean`](EXITD.lean)
- [`GENG.lean`](GENG.lean)
- [`LAWG.lean`](LAWG.lean)
- [`MZ.lean`](MZ.lean)
- [`MZGAME.lean`](MZGAME.lean)
- [`MZPATH.lean`](MZPATH.lean)
- [`MZPLAN.lean`](MZPLAN.lean)
- [`PATH.lean`](PATH.lean)
- [`axioms.txt`](axioms.txt)
