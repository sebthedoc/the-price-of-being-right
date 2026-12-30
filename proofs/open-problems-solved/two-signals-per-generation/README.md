> Priority note (30 December 2026). Answered earlier by others. FrontierEcon (Synth Laboratories), [FE152](https://github.com/synth-laboratories/econ/tree/main/solutions/FE152/v1/), an AI-generated solution dated 21 December 2026 and labelled by them 'Lean checked, human review pending'; we have not checked their Lean file, proves the same bound according to their write-up. They also give a pattern with 298 positions that changes between generations, under which every position has gathered more than two signals per generation after the first. Our answer came later, on 26 December 2026, and our search had missed it. Not counted as solved here.

# Less than two signals per generation

Can everybody learn faster if people watch different others?

*Who asked.* Krishna Dasaratha and Kevin He, Aggregative Efficiency of Bayesian Learning in Networks, [arXiv 1911.10116](https://arxiv.org/abs/1911.10116), version 11 of October 2026, accepted at the *Journal of Political Economy*. The question stands in Section 4.1, page 14:

"An unresolved question is whether asymmetric observation sets could let all agents aggregate more than two signals per generation."

*The answer.* In the long run they cannot, if the sets of watched positions are the same in every generation. For every pattern of who watches whom there is a position that gains at most $2-1/K$ signals per generation, where $K$ is the number of people in a generation. When everybody watches everybody, each position gains exactly this in the limit.

*What it means for prices and markets.* Investors learn from what others did before them. Each has some news of their own, and each action seen carries the news of many. One would think that large generations learn fast. They do not, since the actions of one generation all lean on the same older actions, and nobody can fully tell the shared part from the new. The authors measure this by counting signals: a person has gathered $r$ signals if they are as well informed as somebody who saw $r$ independent pieces of news. They showed that with symmetric patterns each generation adds fewer than two. The theorem says that no clever pattern that stays the same from generation to generation repairs this for everybody. If some learn faster, others stay behind.

*An example with invented figures.* Ten analysts work each year. Each has one piece of news and sees what all ten of the year before concluded. In the second year each gains $10$ signals, in the third $1.98$, and later about $1.90$ a year. After a hundred years an analyst knows as much as $198.5$ pieces of news would tell, although $991$ had been there to be learned from. With two analysts a year the gain goes to $1.5$, with five to $1.8$. The theorem says that no other fixed pattern gives all ten more than $1.9$ a year in the long run.

*The exact theorem.* Generations $t=0,1,2,\ldots$ have $K\ge 1$ positions each. Position $k$ sees the actions of a fixed set $\Psi_k$ of positions in the generation before; the sets can be any. Everybody has a normally distributed signal of their own and acts by Bayes' rule, as in Proposition 1 of the paper. Let $r_{t,k}$ be the number of signals gathered by position $k$ of generation $t$. Then some position $k$ has

$$
\liminf_{t\to\infty}\frac{r_{t,k}}{t}\le 2-\frac{1}{K}.
$$

So it cannot be that from some generation on every position gains more than two signals each time. If all sets are complete, $r_{t+1,k}-r_{t,k}$ goes to $2-1/K$ for every $k$.

*What it does not say.* In single early generations everybody can gain more than two, as in the example. The bound is for the slowest position, and one position alone can do better. The sets are the same in every generation, and only the generation before is seen. Whether $r_{t,k}/t$ always has a limit is not shown.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `slowest_position_liminf`, `not_all_more_than_two` and `complete_network_attains`; `exists_process` shows that the process exists for all sets. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/two-signals-per-generation/Main.lean`. Lean starts from the formula for the best action in Proposition 1 of the paper.

*Known before.* The model, the counting of signals, the bound for symmetric patterns and the limit for the complete one are the work of Dasaratha and He. They also report simulations with $K=100$ in which no position gained more than two in late generations.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the newest versions of the paper and its appendices, at the page of Kevin He, at a survey of the field (Bikhchandani, Hirshleifer, Tamuz and Welch, in the version of 2021), and at the web by title, authors and topic. We found no earlier solution. Not opened: the list of citing works in Semantic Scholar and OpenAlex, and the survey as printed in 2024. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
