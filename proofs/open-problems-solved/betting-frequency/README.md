> Priority note (30 December 2026). Answered earlier by others. The open-math-agents registry (lefttosolve2), in a proof by an AI agent in Lean dated 28 November 2026 ([proofs/arxiv-1801.06737.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1801.06737.lean), credited there to ricnov), claims both conjectures of the paper; we have not compiled it or checked it. Our answer came later, on 26 December 2026, and our search had missed it. What this page adds is our own proof, checked in Lean, which does not need the two assumptions of the paper on gains, losses and the mean. Not counted as solved here.

# Waiting longer before adjusting a bet never helps growth

Does a bettor ever gain by adjusting the stake less often?

*Who asked.* Chung-Han Hsieh, B. Ross Barmish and John A. Gubner, At What Frequency Should the Kelly Bettor Bet?, American Control Conference 2018, pages 5485 to 5490. We read [arXiv 1801.06737](https://arxiv.org/abs/1801.06737), version 2 of 21 August 2018, Section V:

"Conjecture 1: The optimal expected logarithmic growth $g_n^{\ast}$ is non-increasing in $n$; i.e., for all $n\ge 1$, $g_n^{\ast}\ge g_{n+1}^{\ast}$."

The conference print was not open to us.

*The answer.* Yes: the best growth per round with $n+1$ rounds between adjustments is never above the one with $n$ rounds.

*What it means for prices and markets.* Somebody who knows better than the price can make money grow by betting on it. They choose what share of the money to stake, and then let gains and losses run until they next adjust the stake. How much is lost by looking only every second week, or every third? The authors had shown that no waiting time beats adjusting in every round. That leaves open whether, say, five rounds could be better than four. The answer is no: each further round of waiting costs growth, or at best costs nothing. So those who can seldom adjust, because they are slow or because trading is stopped, cannot reach a higher growth than those with the same knowledge who may adjust one round sooner. The theorem leaves out the costs of trading, which speak for waiting, and it needs rounds that are alike and independent.

*An example with invented figures.* A bet doubles the stake with chance $3/5$ and loses it with chance $2/5$. A bettor stakes a share of the money once and lets it run for $n$ rounds. The table gives the best share and the growth per round that it brings.

| Rounds between adjustments | Best share to stake | Growth per round |
|---|---|---|
| 1 | 20 percent | 2.01 percent |
| 2 | 14.7 percent | 1.49 percent |
| 3 | 10.4 percent | 1.07 percent |
| 5 | 4.8 percent | 0.51 percent |
| 10 | 0.5 percent | 0.06 percent |

(Growth is the mean of the natural logarithm of the wealth, per round.)

*The exact theorem.* Let the returns $X(0),X(1),\ldots$ be independent with the same distribution, and let $-1\le X_{\min}\le X(k)\le X_{\max}$ for some numbers $X_{\min}$ and $X_{\max}$. Over $n$ rounds one unit staked returns

$$
X_n=(1+X(0))(1+X(1))\cdots(1+X(n-1))-1
$$

beyond itself. For a share $K$ from $0$ to $1$ let $g_n(K)$ be the mean of $\log(1+KX_n)$ divided by $n$, where the logarithm of zero counts as minus infinity, and let $g_n^{\ast}$ be the highest $g_n(K)$ over all $K$ from $0$ to $1$. Then for every $n\ge 1$

$$
g_n^{\ast}\ge g_{n+1}^{\ast}
$$

The authors also assume that both gains and losses can occur and that the mean of $X(k)$ is above zero. The theorem does not need this. The theorem does not say when the two sides are equal.

*Why.* Take the best share for $n$ rounds. In $n+1$ rounds, leave out each round once and look at the wealth that this share brings over the other $n$. From these $n+1$ numbers one can build a yardstick for the longer time. An inequality of Loomis and Whitney (1949), about functions that each leave out one variable, shows that no share does better over $n+1$ rounds than the yardstick allows.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `BetFreq.conjecture_one`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/betting-frequency/Main.lean`. Lean checks the whole conjecture. It writes $g_n^{\ast}$ as a least upper bound where the paper says maximum. That the two are the same number is shown on paper, and `BetFreq.conjecture_one_attained` gives the statement for a share that reaches the maximum. The figures of the example are not in the Lean file.

*Known before.* The authors proved the comparison with one round, $g_n^{\ast}\le g_1^{\ast}$, for one bet (2019, and the thesis of Hsieh). For several assets this comparison is Conjecture 4.1 of Hsieh ([arXiv 2103.04898](https://arxiv.org/abs/2103.04898)). It follows from a theorem of Algoet and Cover (*Annals of Probability* 16, 1988, page 877), so we do not count it as a problem solved here, although it is in our Lean file too. Kuhn and Luenberger (*Quantitative Finance*, 2010) study how often to adjust when prices move in continuous time. The paper has also a Conjecture 2, on when the growth is the same for all $n$. We do not treat it. A record on Zenodo, since removed, claimed it.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read later papers of the authors and the thesis of Hsieh, looked through the lists of works that cite five of the papers (Semantic Scholar, by title), and searched arXiv, Zenodo and the web by title, authors and topic, also for the words holding period and rebalancing. We found no earlier solution. Not everything was open to us: the prints of the conference and of *Automatica* (2023), papers by Das and others (2014, 2015), the book of Cover and Thomas and a tutorial of 2024 were not opened, OpenAlex gave no answers on that day, and Google Scholar was not used. The older literature on holding periods is large, and we looked at a part of it only.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
