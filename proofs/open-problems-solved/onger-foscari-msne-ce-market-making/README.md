# Chance and common signals bring no new prices when one middle price fits

Can market makers who quote at random or follow a common signal end up at other prices than those of the plain equilibrium?

*Who asked.* Matteo Onger and Luigi Foscari, Equilibria and Learning in Competitive Market Making, [arXiv 2610.30891](https://arxiv.org/abs/2610.30891), version 1 of 22 October 2026, page 11, on the ways to add chance or a common signal to a pure equilibrium:

"What we cannot show in general is the converse: that these are the only routes to an MSNE or CE."

"Indeed, under the regularity of Section 4 and uniqueness of the PSNE mid-price, we establish an asymptotic version of this characterization, but achieving it without such assumptions remains a nontrivial open problem."

Two or more market makers each post a price at which they buy (bid) and one at which they sell (ask). A trader knows the value of the asset. The trader buys at the lowest ask if the value is above the middle of the best two prices, and sells at the highest bid if it is below. A mixed equilibrium (MSNE) lets each maker choose quotes at random. In a correlated equilibrium (CE) a common signal tells each maker what to quote, and nobody gains by quoting something else.

*The answer.* We give a part. For a middle price $m$ let $a(m)$ be the mean value above $m$ and $b(m)$ the mean value below. These are the quotes at which a maker neither gains nor loses. The middle price fits if it lies halfway between $a(m)$ and $b(m)$. If only one $m$ fits, then in every mixed and every correlated equilibrium the best quotes are almost surely $a(m)$ and $b(m)$, and at least two makers post each of them. That is a pure equilibrium, in which the other makers do not trade. If several middle prices fit, this can fail: there is a value with a density and a mixed equilibrium of two makers in which the best ask is random without any single likely price, and the best quotes are almost surely not the zero-profit quotes of any fitting middle price. The possible values in this example lie in three separate intervals.

*What it means for prices and markets.* One may fear that dealers keep the gap between bid and ask wide by quoting at random or by following a common signal, without any promise to each other. In this model, with one round of trading, they cannot if only one middle price fits. The gap is then what covers the losses to a trader who knows more, and no more. Two makers are enough. The result says nothing about dealers who meet again and again and can punish each other later.

*An example with invented figures.* An asset is worth between $0$ and $100$ euros, and all values are equally likely. The only middle price that fits is $50$. The mean value above it is $75$ and the mean below is $25$, so in every equilibrium the best quotes are $25$ and $75$ euros. If high values are more likely, in proportion to the value, the middle price is $61.80$, and the best quotes are $41.20$ and $82.40$ euros.

*The exact theorem.* The value $V$ has a distribution on $[0,1]$ in which no single value has a positive chance. There are $N\ge 2$ makers with quotes $0\le b_i\le a_i\le 1$. The lowest ask is $X$ and the highest bid is $Y$, and makers with the same best quote share the trade equally. Let $a(m)=E[V|V\gt m]$ and $b(m)=E[V|V\lt m]$. Suppose that

$$
\frac{a(m)+b(m)}{2}=m
$$

holds for exactly one $m$ with values on both sides. Then in every correlated equilibrium, and so in every mixed one, almost surely $X=a(m)$ and $Y=b(m)$, and at least two makers post each of these quotes.

*Without a single fitting middle price.* There is an atomless distribution of $V$ on $[0,1]$ with a density, and a mixed equilibrium of two makers, such that $X$ takes no value with positive probability and almost surely $(X,Y)$ is not $(a(m),b(m))$ for any fitting $m$. In the example $V$ is uniform on $[0.41,0.59]$ with probability $3/5$ and uniform on two intervals of width $0.04$, placed symmetrically about $1/2$, with probability $1/5$ each.

*What it does not say.* If several $m$ fit, $X$ and $Y$ still lie between the lowest and the highest of these quotes, but they need not equal any of the pairs. The example that shows this has gaps between its possible values. The authors write of a value with support $[\underline v,\bar v]$; we have not shown such an example for a value whose support is a whole interval. It also stays open what happens under their further condition with a whole interval of fitting $m$, and when several $m$ fit but only one gives a pure equilibrium. The authors assume a density with a further condition and one pure equilibrium, and their result is a limit for two makers on a grid of prices. We need no density, and the result is exact for any number of makers. But we ask that one $m$ fits, which without their condition is more than one pure equilibrium. So their assumption of uniqueness is changed and not removed.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `all_equilibria_trivial`, `all_msne_trivial` and `other_equilibrium` (the example). Lean 4.36.0 with Mathlib accepts it (28 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/onger-foscari-msne-ce-market-making/Main.lean`. The bounds for several middle prices are `lower` and `upper`. In Lean a correlated equilibrium is defined for all prices between $0$ and $1$; the paper defines it on a grid. The second case of the example was computed apart from Lean.

*Known before.* The model, the pure equilibria, their existence and the question are the work of Onger and Foscari. For sellers who compete by price on one side of a market, Ole Jann and Christoph Schottmüller, Correlated equilibria in homogeneous good Bertrand competition (2015), show that correlated equilibria bring nothing new; we know this work from its summary only. Here the two sides of the market are tied together by the middle price.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at older work on competition by price, at later papers on arXiv, at Zenodo and at the web. We found no earlier solution. Not opened: older journal papers behind a paywall. Semantic Scholar and OpenAlex did not answer, and Google Scholar was not used. On 28 December 2026 the paper still had one version and two web searches found no answer to this question.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
