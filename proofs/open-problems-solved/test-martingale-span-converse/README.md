> Priority note (30 December 2026). That the conjecture fails without a condition, and holds when the null is convex, also for bettors who see less, was shown before us according to the Lean library [LMLExplore](https://github.com/LeanMachineLearning/LMLExplore/blob/main/LMLExplore/EValues/PowerOne/TestMartingale.lean) (15 November 2026; we have not compiled it). What we add is the case where every null law gives a positive probability to all that is possible under the alternatives, and the failure of the converse with the convex hull.

# A fair bet against a mixture of models

When can a fair bet expose a wrong family of models?

*Who asked.* Zhenyuan Zhang, Aaditya Ramdas and Ruodu Wang, On the existence of powerful p-values and e-values for composite hypotheses, *Annals of Statistics* 52(5), 2024, pages 2241 to 2267. The words are those of [arXiv 2305.16539](https://arxiv.org/abs/2305.16539), version 4, Section 7, page 28:

"We conjecture that the converse direction in the above corollary also holds, perhaps with some additional conditions; in other words, we conjecture that if a test martingale for $\mathcal{P}$ has power one against $\mathcal{Q}$, then the span of $\mathcal{P}^{\mathrm{mar}}$ does not intersect $\mathcal{Q}^{\mathrm{mar}}$."

A test martingale for $\mathcal{P}$ is a bet that starts at $1$, never falls below $0$ and is fair under every model in $\mathcal{P}$. It has power one if its mean logarithm goes to infinity under every model in $\mathcal{Q}$. The span contains all sums of the null laws with weights of either sign.

*The answer.* Without a condition the conjecture is false. With either of two conditions it is right: if the family of null laws is convex, so that it contains all its mixtures, or if every null law gives a positive probability to all that is possible under the alternatives.

*What it means for prices and markets.* A model of prices can be tested by betting against it. If the bet is fair under the model and still grows and grows, the model is in doubt. Often one does not test a single model but a family. The question is which rival models such a bet can expose. The answer shows a trap. A bet may be fair under each model of the family and yet grow when the truth switches between them from day to day. So growth of the bet does not mean that the truth has nothing to do with the models tested. If the switching models are put into the family as well, the bet no longer exists.

*An example with invented figures.* One model says that a price rises every day, another that it falls every day. The bet stands at $1$ euro as long as all days so far went the same way. Once both a rise and a fall have been seen, it stands at $2^t$ euros on day $t$. Under each model it stays at $1$, so it is fair. In truth the price rises or falls with equal chance. Then the mean logarithm is $0.69$ after two days, $2.43$ after four, $5.50$ after eight and $8.31$ after twelve, and grows for ever. Yet the truth is an even mixture of the two models. Now take as the family all coins with a chance of a rise between $0.4$ and $0.6$, and as the truth a chance of $0.8$. The truth lies in the span, and the family is convex. So no bet on these data that is fair for the whole family can have power one.

*The exact theorem.* Observations are independent and each has the same law. The martingale is adapted to the data.

- There are a null family and an alternative, all with a common reference measure, such that a test martingale has power one although the alternative lies in the span.
- If the null family is convex, and a test martingale has power one against $\mathcal{Q}^{\mathrm{mar}}$, then the span of the null laws does not meet $\mathcal{Q}^{\mathrm{mar}}$. This holds also if the bettor sees less than the full data.
- The same conclusion holds for bets on the full data if every alternative is absolutely continuous with respect to every null law.
- The converse of the corollary itself, with the convex hull of $\mathcal{Q}^{\mathrm{mar}}$ in place of $\mathcal{Q}^{\mathrm{mar}}$, fails even for one null law: a fair coin against the two coins with chances $1/4$ and $3/4$.

*What it does not say.* The weakest condition under which the conjecture holds is not found.

*A remark on Remark 7.2.* Its second half says, for the convex hull of finitely many laws, that a bettor who sees less than the full data can have a nontrivial test martingale. We read "nontrivial" as the paper defines it for e-variables: a mean above $1$ under the alternative. In this sense the sentence holds for the finite set of laws, of which Theorem 4.9 of the paper speaks, and not for its convex hull. This concerns the version on arXiv; we did not open the print.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `conjecture_fails`, `converse_of_convex_any_filtration`, `converse_of_dominated` and `converse_with_hull_fails`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/test-martingale-span-converse/Main.lean`. Lean sets the logarithm of $0$ to $0$. This does no harm, since it also proves that the mean of the bet is $1$.

*Known before.* The notions, the corollary and the conjecture are the work of the authors. The convex case follows in substance from the first half of their Remark 7.2.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the twelve works that Semantic Scholar lists as citing it (by title, seven searched in the text), at later papers on such bets, at Crossref, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the article as printed. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
