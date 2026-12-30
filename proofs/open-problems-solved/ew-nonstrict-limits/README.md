> Priority note (30 December 2026). Answered earlier by others. A manuscript in the repository [EDGE-Public](https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/cyclic-exponential-weights-moment-transition), of 28 November 2026 (Theorem 3.2 and Proposition 3.3), claims that on every odd cycle of at least three players a pure equilibrium that is not strict, and whose support is smaller than that of another such equilibrium, is the limit with probability one. It is a written proof, without Lean, and we have not checked it. Our answer came later, on 26 December 2026, and our search had missed it. Not counted as solved here.

# Learning players can settle where changing would cost nothing

Can players who learn from what paid settle where changing would cost them nothing?

*Who asked.* Maurizio D'Andrea, Fabien Gensbittel and Jérôme Renault, Games played by Exponential Weights Algorithms, [arXiv 2407.06676](https://arxiv.org/abs/2407.06676), version 2 of 18 November 2026, page 23, Section 7, item 1 (the paper has appeared in *Mathematics of Operations Research*):

"1. What are the possible limits of the EW process? We have shown in Theorem 2 that any limit has to be a Nash Equilibrium with Equalizing Payoff. However, in all our examples all limits of EW processes are NEEP with maximal support. Does this property generalize to any game ? In particular, can a pure, but not strict, Nash equilibrium be a limit of a EW process ?"

A NEEP is an equilibrium in which each player earns the same with all actions they still use, whatever the others happen to play. It has maximal support if no other one uses all its actions and more.

*The answer.* The property does not hold in every game, and a pure equilibrium that is not strict can be a limit. In a game of four players with two actions each this happens with probability at least one half from a given start, although another equilibrium of the same kind uses more actions. Which limits are possible in all, the first question of the item, stays open.

*What it means for prices and markets.* Traders who turn more and more to what has paid so far try other things now and then. One would expect them to stop trying only where trying costs something. The theorem says that this is not needed. In our game nobody loses anything by trying something else once all have settled, and still they settle. The reason is a circle: whoever tries makes trying a little better for the next one and much worse for the one before. So the trying goes round among them, and gets rarer with each round. An observer who sees that all do the same cannot conclude that doing something else would cost them.

*An example with invented figures.* Four traders each choose every day whether to stay at home or to try a new market. Staying always earns $0$. Three of them stand in a circle. For each of these, trying earns $1/2$ if the one before tries on the same day, and costs $2$ if the one after does. The fourth affects nobody, and for this one trying costs $2$ for each of the three who try. At the start each tries on one day in $25$. From one day to the next each multiplies the weight of trying by $e^{u}$, where $u$ is what trying would have earned that day. With probability at least one half the chance that anybody tries goes to zero for all four. Yet once the others stay at home, trying would earn each of them $0$ too, just like staying.

*The exact theorem.* A game has finitely many players with finitely many actions. At every stage each player draws an action by their own weights, independently of the others, and then multiplies the weight of every action $a$ by $e^{\eta u}$, where $u$ is what $a$ would have paid against the actions of the others and $\eta\gt 0$ is a fixed rate. There are a game of four players with two actions each, rates and positive starting weights, and a pure Nash equilibrium $x$ in it such that:

- $x$ is not strict: a player who changes alone loses nothing;
- there is a NEEP that uses all actions of $x$ and at least one more;
- the players' chances of playing each action converge to $x$ with positive probability.

The game is that of the example, with all rates $1$ and starting weights $24$ and $1$.

*What it does not say.* This is one game and one start, and nothing is said about how common it is. In a game whose payoffs are drawn at random it does not happen, by the authors' Corollary 3: our game has ties. Lean shows that the probability is positive; that it is at least one half is shown on paper.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `nonstrict_limit`. That such a process exists for every game and start is `exists_EW`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/ew-nonstrict-limits/Main.lean`.

*Known before.* The model, the notion of a NEEP and the theorem that every limit is one are the work of the authors. In their Example 6, with two players, the limit always has maximal support. That play among three can circle ever closer to a corner is an old theme in the theory of evolution (rock, paper, scissors with losses larger than gains). Giannou, Vlatakis-Gkaragkounis and Mertikopoulos ([arXiv 2101.04667](https://arxiv.org/abs/2101.04667)) show that such points are not stable when the rate of learning goes down over time; that does not rule out what we find at a fixed rate.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at both versions on arXiv, at the lists of papers of the authors, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the text of the journal and the thesis of D'Andrea (2023). OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
