> Priority note (30 December 2026). Answered earlier by others. FrontierEcon (Synth Laboratories), [FE232](https://github.com/synth-laboratories/econ/tree/main/solutions/FE232/v1/), an AI-generated solution dated 21 December 2026 and labelled by them 'Lean checked, human review pending'; we have not checked their Lean file, proves the same theorem according to their write-up. [FE1](https://github.com/synth-laboratories/econ/tree/main/solutions/FE1/v1/), committed shortly before it, had it under the added assumption that telling more never costs less. Our answer came later, on 26 December 2026, and our search had missed both. Not counted as solved here.

# Three rules are enough to fix the price of information

Must one assume that nearly equal studies cost nearly the same?

*Who asked.* Luciano Pomatto, Philipp Strack and Omer Tamuz, The Cost of Information: The Case of Constant Marginal Costs, *American Economic Review* 113(5), 2023, online appendix, Section A (also in [arXiv 1812.04211](https://arxiv.org/abs/1812.04211)), on the continuity axiom:

"As we show in Theorem 5 it is not required when there are only two states, and we conjecture that it is not required in general."

Section H, which is about bounded experiments and costs that never fall when an experiment tells more, says: "Nevertheless, we conjecture that the continuity axiom is generally redundant."

*The answer.* The conjecture of Section A is right: the axiom can be left out for all experiments of the paper's main theorem, for any finite number of states. It is enough that equally informative experiments cost the same. The conjecture of Section H was settled earlier by Bordoli and Iijima ([arXiv 2509.00229](https://arxiv.org/abs/2509.00229), Appendix B.3.3), and we do not claim it.

*What it means for prices and markets.* What does it cost to find out more about a firm? Models of attention and of research need a formula, and the choice shapes what they predict. The authors start from rules that a price of information should obey if it is bought like any other good at a constant price. A second independent study costs as much as the first. A lottery ticket for a study that wins half the time costs half as much as the study. From these rules and a technical one, that nearly equal studies cost nearly the same, they derive a formula: the price is a weighted sum of how well the study tells each pair of states apart. The theorem says that the technical rule is not needed. So whoever rejects the formula has to reject one of the plain rules.

*An example with invented figures.* A firm is sound or not. A study says which, and is wrong once in four times. How well it tells the two states apart is measured by $\frac{1}{2}\ln 3\approx 0.549$ in either direction. If the weights are $2$ and $3$, the study costs $5\cdot 0.549\approx 2.75$. Two such studies cost $5.49$, and half a chance of one costs $1.37$. The theorem says that every price that obeys the three rules has this form, with some weights.

*The exact theorem.* There are finitely many states. An experiment gives a distribution $\mu_i$ of signals for each state $i$; no signal excludes a state, and the logarithms of the likelihood ratios have finite moments of all orders. A cost gives each experiment a number, zero or more. Suppose that:

- experiments that are equivalent in the sense of Blackwell cost the same (Axiom 1);
- two independent experiments together cost the sum of their costs (Axiom 2);
- an experiment that is made with probability $\alpha$ only, and otherwise tells nothing, costs $\alpha$ times as much (Axiom 3).

This holds if and only if there are weights $\beta_{ij}\ge 0$ such that the cost is

$$
\sum_{i\ne j}\beta_{ij}\int\log\frac{d\mu_i}{d\mu_j}d\mu_i.
$$

*What it does not say.* If only bounded experiments have a price, our theorem does not apply; there one also assumes that telling more never costs less.

*Lean.* The file is [lean/PstContinuityAxiom.lean](lean/PstContinuityAxiom.lean), and the theorem to read is `PST.continuity_axiom_redundant`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/continuity-axiom/lean/PstContinuityAxiom.lean`. In Lean two experiments count as equivalent if the logarithms of their likelihood ratios have the same distribution in state $0$. That this is equivalence in the sense of Blackwell is Lemma 1 of the authors' Appendix B in one direction and a standard fact in the other; both steps are on paper. The figures of the example were computed apart from Lean.

*Known before.* The rules, the formula and the theorem with continuity are the work of the authors, who also need no continuity for two states and bounded experiments. The case of bounded experiments with any finite number of states is due to Bordoli and Iijima.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at all versions on arXiv, at the paper of Bordoli and Iijima, at the works of 2025 and 2026 that are listed as citing the article, at Zenodo, and at the web by title, authors and topic. We found no earlier solution for the experiments of the main theorem. Not opened: Torgersen's book of 1991 and a book of Ruzsa and Székely of 1988, which treat related questions. About 50 works that cite the article were seen by title only. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
