# Two demands leave only one measure of the cost of learning

Is there a second measure of the cost of learning that meets two natural demands?

*Who asked.* Alexander W. Bloedel and Weijie Zhong, The Cost of Optimally Acquired Information, [arXiv 2511.05466](https://arxiv.org/abs/2511.05466), version 1 of 7 November 2025, pages 36 and 37, Section 5.3:

"While we conjecture that the MLR cost does not uniquely characterize the intersection of SLP and Prior Invariance: (a) it is currently the only known example in this class, and (b) its key properties are common to other cost functions that might exist in this class."

SLP, sequential learning-proofness, says that nobody can learn the same for less by going in steps. Prior invariance says that the cost of a test depends on the test alone and not on what one believed before, as long as the same states were held possible. MLR stands for minimal likelihood ratio.

*The answer.* The conjecture is false for the costs that the authors treat in their Theorem 5, those with rich domain. Such a cost is finite for every test that never rules out a state for certain, or comes near to it without limit, and for no other test except learning nothing. Among them the MLR cost is the only one with both properties, up to a positive factor. If every test has a finite cost and there are at least three states, the authors' conjecture that there are other such costs is right.

*What it means for prices and markets.* How much investors find out depends on what it costs them, and models of this need a measure of that cost. One can write down many. Two demands seem natural. If a cheaper way in steps existed, one would take it, so the stated cost should already be the lowest. And a test, like a credit check, costs the same whoever orders it, whatever they believe. The theorem says that whoever accepts both has no choice left but the unit. The measure that remains is plain: the part of a test in which all states give the same answers equally often costs nothing, and the rest is paid for by its size.

*An example with invented figures.* A credit check says "sound" of nine in ten sound firms and of two in ten unsound ones. Whatever the state of the firm, "sound" comes at least two times in ten and "unsound" at least one time in ten. These three tenths teach nothing. So the MLR cost is $1-0.3=0.7$, if a check that never errs costs $1$. A check that says "sound" of six in ten sound firms and five in ten unsound ones costs $1-0.5-0.4=0.1$. By the theorem, every cost that meets the two demands makes the one check seven times as dear as the other. This holds for a buyer who thinks nearly all firms sound as well as for one who does not.

*The exact theorem.* There are finitely many states, at least two. What a test teaches is given by $\pi$, the distribution of the belief after it, and $p$ is the belief before it. A cost $C$ gives every $\pi$ a value from $0$ to $\infty$, and $0$ if nothing is learned. The MLR cost of $\pi$ is the mean of

$$
1-\min_{\theta:p(\theta)\gt 0}\frac{q(\theta)}{p(\theta)}
$$

over the beliefs $q$ after the test. Let $C$ be finite exactly for learning nothing and for those $\pi$ whose beliefs lie in a compact set of beliefs that hold every state possible. If $C$ has both properties and is not zero for all of these, then there is a number $c\gt 0$ such that $C(\pi)$ is $c$ times the MLR cost of $\pi$ for all of them.

If $C$ is finite for every $\pi$ instead, the same holds for all tests of somebody who holds every state possible beforehand, provided that $C$ is not zero for all of these.

*What it does not say.* If $C$ is finite for every $\pi$, the factor may be another one for people who rule out some states beforehand, so there it is not the only cost. And if nothing is asked about where $C$ is finite, there are empty cases, such as an infinite cost for everything.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `MLRUnique.MLR_unique_rich`; the second part is `MLRUnique.MLR_unique_full`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/bloedel-zhong-mlr/Main.lean`. That the factor can differ between groups of states is shown on paper only. The figures of the example were computed apart from Lean.

*Known before.* The framework, the MLR cost and the proof that it has both properties are the work of the authors. So is a step that we use, that the cost of a test that is run only with some probability is proportional to that probability. Their Corollary 6 already has one case: all tests that show for certain in which group of states the truth lies cost the same. For costs that are finite for every test, FrontierEcon (Synth Laboratories), [FE279](https://github.com/synth-laboratories/econ/tree/main/solutions/FE279/v1/), dated 24 December 2026 and labelled by them 'Lean checked, human review pending'; we have not checked their Lean file, had given such a cost before us, for three states or more: the MLR cost with another factor inside than on the faces. Our theorem for rich domain is not in it.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the later work of both authors, at the 25 works that Semantic Scholar lists as citing it (by title, and ten papers in full text), at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the copy of the paper on SSRN and the page of one author, which asks for a sign-in. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
