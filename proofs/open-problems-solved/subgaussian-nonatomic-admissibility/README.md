> Priority note (30 December 2026). For independent and identically distributed observations without atoms, admissibility was proved before us, according to the Lean library [LMLExplore](https://github.com/LeanMachineLearning/LMLExplore/blob/main/LMLExplore/EValues/SubGaussian/AdmissibleEProcess.lean) (15 November 2026; we have not compiled it). Our statement is for the conditional reading. We have not checked whether either result implies the other.

# The standard bet against small errors cannot be improved

Can the standard bet against a claim of small errors be improved?

*Who asked.* Aaditya Ramdas, Johannes Ruf, Martin Larsson and Wouter Koolen, Admissible anytime-valid sequential inference must rely on nonnegative martingales, [arXiv 2009.03167](https://arxiv.org/abs/2009.03167), version 3 of 5 November 2022, end of Section 9, page 30:

"Despite the substantial progress made above, it remains unclear to us whether (23) is admissible for the class of all nonatomic 1-subGaussian distributions, that is continuous distributions which may or may not have densities with respect to the Lebesgue measure."

A few lines later: "We do conjecture that admissibility continues to hold, but a formal proof evades us at the present moment." Here (23) is the process $\exp(X_1+\cdots+X_t-t/2)$.

*The answer.* The conjecture is right when the condition is asked of each observation given those before it. The paper does not spell out what "nonatomic" means for a whole sequence. Other readings give other classes, and they are not treated here.

*What it means for prices and markets.* A claim about risk can be tested by betting against it. Somebody says that the daily error of a price model has mean zero and is no wilder than a normal curve with variance one. A doubter starts with one euro and makes a bet each day that is fair, or worse than fair, if the claim is true. If the doubter grows rich, the claim is in doubt, and one may look at any time. The question is whether the standard bet wastes money: could another bet, just as fair, never pay less and sometimes pay more? The authors showed that it could not, if the errors may be of any kind, and also not if they have a density. In between lie errors without single values of positive probability. A smaller class makes fairness less demanding, but also gives fewer cases in which to be better, so neither result settles it.

*An example with invented figures.* The errors of three days are $0.8$, $1.5$ and $-0.2$. The standard bet then stands at $\exp(2.1-1.5)\approx 1.82$ euros. Suppose somebody offers a bet for one day that never pays less and pays $0.10$ euros more on some set of errors between $-1$ and $1$, a set that can occur. The proof builds an allowed distribution under which this bet pays more than one euro on average, about $0.0000007$ more. It is a normal curve made very slightly narrower, with the probability of an interval of length $0.001$ moved onto that set. So the better bet was not fair.

*The exact theorem.* Take the class of all laws of $X_1,X_2,\ldots$ under which, almost surely, the law of each $X_t$ given the past has mean zero, gives no single value a positive probability, and satisfies

$$
E[e^{\lambda X_t}\mid X_1,\ldots,X_{t-1}]\le e^{\lambda^2/2}\quad\text{for all real }\lambda.
$$

Let $e_t=\exp(X_1+\cdots+X_t-t/2)$. Let $g_t\ge 0$ be a function of $X_1,\ldots,X_t$ for each $t$, with mean at most $1$ at every time $t$ under every law of the class. If $g_t\ge e_t$ almost surely, at all times and under all these laws, then $g_t=e_t$ almost surely, at all times and under all these laws.

*What it does not say.* The paper asks for a mean of at most $1$ also when one stops at a time chosen on the way. We ask it of $g$ only at fixed times. This allows more rivals, so the result covers those of the paper.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `subgaussian_eprocess_admissible`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/subgaussian-nonatomic-admissibility/Main.lean`. Rivals that use a random number drawn at the start are covered in Lean for one observation. For all times they are covered on paper, by averaging over that number. That the process (23) is itself fair is known, and is not proved in the last theorem.

*Known before.* The process (23) is standard. The notion of admissibility used here, both neighbouring results (Theorem 35 and Proposition 36 of the paper) and the conjecture are the work of the authors. Their proof for all distributions moves probability onto a single point, which is not allowed here. Ours follows its plan and moves the probability onto a set without such points.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at 27 of the 168 works that Semantic Scholar lists as citing it, at later papers of the authors (by abstract), at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the other citing works, and the full text of two later papers by Larsson, Ramdas and Ruf (2025, 2026). OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
