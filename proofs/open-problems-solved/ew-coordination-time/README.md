> Priority note (30 December 2026). Answered earlier by others. A manuscript in the repository [EDGE-Public](https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/cyclic-exponential-weights-moment-transition), of 28 November 2026, claims that the time has finite moments of every order in these games. It is a written proof, without Lean, and we have not checked it. Their bound has another form than ours: it grows more slowly when the starting chance of agreement is small, while ours tends to zero when that chance tends to one. Our answer came later, on 26 December 2026, and our search had missed it. Not counted as solved here.

# How long it takes until players agree for good

How long until players who learn from each other agree for good?

*Who asked.* Maurizio D'Andrea, Fabien Gensbittel and Jérôme Renault, Games played by Exponential Weights Algorithms, [arXiv 2407.06676](https://arxiv.org/abs/2407.06676), version 2 of 18 November 2026, page 23, Section 7, item 3 (the paper has appeared in *Mathematics of Operations Research*):

"More generally, in the class of strict coordination games, our results imply that there exists a random time $T$ such that the players always play one of the strict Nash equilibria after stage $T$. Is it possible to have any quantitative estimate to bound $T$ ? Is it true that $T$ is integrable?"

We read "strict coordination games" as the strong coordination games of their Definition 4: every player gains if all do the same, and nobody gains anything otherwise.

*The answer.* Both are true in these games: $T$ has a finite average, and the average is at most a constant times $1/q_0-1$. Here $q_0$ is the chance that in the first round all play the action on which they are most likely to agree.

*What it means for prices and markets.* Traders gain from being where the others are: on the same exchange, in the same currency, with the same standard contract. Suppose that each turns more and more to what has paid so far. The authors showed that in the end all settle on one place for ever. But something can be certain to happen and still take infinitely long on average. The theorem rules this out. It also says what the average time depends on: the more likely the players are to agree at the start, the sooner it is over.

*An example with invented figures.* Two traders choose between two exchanges in every round. A round pays $1$ to both if they meet, and nothing otherwise. After each round each trader doubles the weight of the exchange where the other one was. Both start with equal weights, so $q_0=1/4$. Before the first round the chance that they will meet at one and the same exchange from then on for ever is about $9$ percent. After ten rounds it is $81$ percent on average, and after twenty $98.7$ percent. The average number of rounds until they are settled is $6.9$. The bound of the proof is far larger than that; it is made to hold for every game and every start.

*The exact theorem.* There are $n\ge 2$ players with the same finite set of actions. Player $i$ gets $u_i(a)\gt 0$ if all play the same action and $0$ otherwise. At every stage each player draws an action by their own weights, independently of the others. They then multiply the weight of every action $k$ by $e^{\eta_i u}$, where $u$ is what $k$ would have paid against the actions of the others and $\eta_i\gt 0$ is a fixed rate, and scale the weights to sum $1$. At the start all weights $p_0(i,k)$ are positive. Let $T$ be the first stage from which on all play one and the same action for ever. Then $T$ is finite with probability one and has a finite mean, and

$$
E[T]\le C\left(\frac{1}{q_0}-1\right),\qquad q_0=\max_k\prod_i p_0(i,k),
$$

with a constant $C$ that depends on the game and the rates $\eta_i$, but not on the start.

*What it does not say.* Lean shows that $C$ exists. The proof on paper gives a formula for it, which is very large, and we do not claim that it is the best. The first sentence of item 3, on a formula for the chance of ending at a given action, is not answered here. Games in which players also gain something without all doing the same are outside the theorem.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `lockTime_integrable`. That such a process exists for every game and every start is `exists_EWProcess`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/ew-coordination-time/Main.lean`. The figures of the example were computed apart from Lean, by two routes.

*Known before.* The model is the work of the authors, and so is the theorem that the players settle with probability one (their Theorem 3). Our proof starts from a step of theirs: in their Lemma 7 they follow the value $1/\max_k\prod_i p_i(k)$ from stage to stage and show that it falls on average when it is large. Related work: Hirota ([arXiv:2611.20407](https://arxiv.org/abs/2611.20407), Remark A.2) bounds the chance that a learning rule with noise fails to settle on a given equilibrium of a game with two players, for small steps.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at both versions on arXiv, at the lists of citing works of Crossref, OpenCitations and Semantic Scholar, which are empty, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the text of the journal. One work that a web search counts as citing the paper could not be identified. OpenAlex and Google Scholar gave no answers.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
