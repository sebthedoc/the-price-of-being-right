# With two bidders an auction can stay efficient and honest although bidders have income effects

Can an auction of several objects be efficient and honest when what a bidder would pay depends on the money left?

*Who asked.* Komal Malik and Debasis Mishra, Pareto Efficient Combinatorial Auctions: Dichotomous Preferences Without Quasilinearity, Journal of Economic Theory 191, 2021, article 105128 ([10.1016/j.jet.2020.105128](https://doi.org/10.1016/j.jet.2020.105128)). Remark 1 on page 26 of the version [arXiv:2009.12114v1](https://arxiv.org/abs/2009.12114v1) says:

"We do not know if the impossibility result holds for $n=2$ or $n=3$ when $m\gt2$, but we conjecture that it does not."

Here $n$ is the number of bidders and $m$ the number of objects. Several different objects are sold at once, and a bidder may buy any bundle. An auction is called *desirable* if it has four properties. Telling the truth is best for each bidder, whatever the others say. No other allocation and payments make somebody better off, the seller included, without making another worse off. No bidder regrets taking part. And no bidder is paid by the seller.

If a bidder's value of a bundle does not depend on the payment, the auction of Vickrey, Clarke and Groves has all four. The authors look at bidders with simple needs: a bundle is either good enough or useless, and all bundles that are good enough are worth the same fixed amount. To these bidders they add a single other preference $R_0$. It does not value all objects alike, two objects together are worth less to it than the sum of both, and it has an *income effect*: the more it has paid, the less extra it will pay for a better object. Their Theorem 4 says that with at least four bidders no auction is then desirable, whatever the $R_0$ is. With two objects three bidders are enough for this.

*The answer.* For two bidders the conjecture is right: the impossibility does not hold. For every number of objects from two up we give one preference $R_0$ of the required kind, and an auction for two bidders that has all four properties. For three bidders with more than two objects only some cases are settled, and the authors' conjecture stays open there, so this answers a part of the question.

*What it means for prices and markets.* In large auctions, for example of radio licences, bidders often have to borrow, and what they would pay for one more licence depends on what they have already paid. The theorem of Malik and Mishra says that with four or more bidders a single preference of this kind always rules out a desirable auction. Our example shows that with two bidders it need not. Each bidder can be asked a price that depends only on the other. The price of a bundle is the most that the other bidder would pay to add it, when that bidder already has all the remaining objects for nothing. No bidder can change the own prices by a false report, and in our example both can get what they like best at these prices.

*An example with invented figures.* Licences for three regions are for sale: North, South and East. Bidder A has the preference $R_0$. At no payment, A would pay up to $13.1$ million euros for North, with or without the others, and up to $10$ million for South, East or both. If South costs nothing, A would pay $5$ million to have North instead. If South costs $10$ million, A would pay only about $3.1$ million more for North. Bidder B has simple needs.

- If B needs all three and values them at $12$ million, A gets all three and pays $12$ million. If B values them at $15$ million, B gets them and pays $13.1$ million.
- If B needs North and South together and values the pair at $20$ million, B gets both and pays $5$ million. A gets East for nothing.
- If B is a bidder just like A, one of them gets North for $5$ million and the other gets South and East for nothing. Both like these two outcomes equally well.

*The exact theorem.* Let $M$ be a finite set of $m\ge2$ objects. Choose an object $o\in M$ and let

$$
k(t)=\frac{3t-\sqrt{t^2+2}}{2}.
$$

Let $R_0$ be the preference over bundles $A$ and payments $t$ with the utility

$$
u(A,t)=-k(t)\text{ if }o\in A,\qquad u(A,t)=-t\text{ if }o\notin A\ne\emptyset,\qquad u(\emptyset,t)=-t-1.
$$

It meets all assumptions of Theorem 4 of the article (classical, heterogeneous demand, strict decreasing marginal willingness to pay, strict positive income effect). Let $\mathcal{D}$ be the set of all quasilinear dichotomous preferences (the bidders with simple needs) together with $R_0$. Then there is a mechanism for two agents on $\mathcal{D}^2$ that is dominant strategy incentive compatible, Pareto efficient, individually rational and without subsidy. So the statement of Theorem 4 is false for $n=2$ and every $m\ge2$.

*Three bidders (partial).* With three bidders and three or more objects the impossibility of Theorem 4 still holds for every preference $R_0$ meeting the theorem's conditions in which all objects together are worth no more, at payment zero, than the best single object. This includes every unit-demand preference with different objects, among them the $R_0$ of the two-bidder auction above. So with such an $R_0$ the third bidder destroys the auction. Whether some other $R_0$ admits a desirable auction for three bidders is not known: the authors' conjecture stays open there.

*A necessary condition.* Let $R_0$ meet the theorem's conditions and let $a$ and $b$ be two objects. Let $e_a$ be the payment at which $R_0$ finds $\lbrace a,b\rbrace$ exactly as good as $b$ for free, and $e_b$ the payment at which it finds $\lbrace a,b\rbrace$ as good as $a$ for free. With three bidders and at least three objects, a desirable auction can exist only if $R_0$ is indifferent between $a$ at price $e_a$ and $b$ at price $e_b$.

*Lean for three bidders.* `no_desirable_wp` and `necessary_balance`. The Lean file writes a preference as a utility function and uses only single-minded bidders next to $R_0$, which is a smaller domain than the article's. No human referee has examined the proof. The file is [ThreeBidders.lean](ThreeBidders.lean).

*What it does not say.* For three bidders only the cases above are settled. The two bidder theorem shows one preference $R_0$. It does not say for which others there is such an auction. Our $R_0$ wants only one object (unit demand), a kind of preference that the article names as meeting its conditions. If more preferences are added to $\mathcal{D}$, a desirable auction may no longer exist. We claim no error in the article.

*Lean.* The theorems to read are `exists_desirable_two_agents` and `impossibility_fails_two_agents` in [TwoAgents.lean](TwoAgents.lean). The first gives the preference and the auction. The second says that the statement of Theorem 4 is false for two agents. The definitions of the article stand at the head of the file, for any number of agents, and the four properties are in `Desirable`. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/malik-mishra-robust-dichotomous-n23/TwoAgents.lean`.

*Known before.* The model, the four properties and Theorem 4 are from the article. The idea of the prices was known for identical units: Hiroki Shinozaki, Tomoya Kazumura and Shigehiro Serizawa, Efficient and Strategy-Proof Multi-Unit Object Allocation with Money, ISER Discussion Paper 1097, 2020 ([RePEc](https://ideas.repec.org/p/dpr/wpaper/1097.html)), Propositions 4 and 5. For two agents and an even number of identical units they say exactly when such a rule exists on a domain with one added preference. Their domain has no different objects and no bidders with simple needs in the sense above.

*How we searched.* On 26 December 2026 we went through the titles and abstracts of the works that Semantic Scholar ($18$) and OpenCitations ($16$) list as citing the article, and opened those nearest to the question. We also looked at arXiv, Crossref, DataCite, Zenodo and the list of works of Mishra. A second search was made by an AI session that had no part in the solution. We found no earlier answer, for two bidders or for three. Not opened: the journal's print of the article, the full text of Malik's thesis (2022), Shinozaki (Economics Letters, 2023), Shinozaki (SSRN 5196224) and Wakabayashi, Sakai and Shinozaki (Journal of Mathematical Economics, 2026). OpenAlex did not give us its list of citing works.

For the three bidder results we searched again on 30 December 2026: web searches and the works that OpenCitations lists as citing the article ($16$, by title). We opened or searched Malik's thesis (2022), Shinozaki, Kazumura and Serizawa (Economic Theory, 2025), Shinozaki and Serizawa (ISER Discussion Paper 1292) and Kazumura, Mishra and Serizawa ([arXiv:2602.16211](https://arxiv.org/abs/2602.16211)). We found no earlier answer. Not opened: the journal's print of the article, the author's copy at the Indian Statistical Institute, the SSRN papers and the other citing works.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
