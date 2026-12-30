> Priority note (30 December 2026). Answered earlier by others. FrontierEcon (Synth Laboratories), [FE226](https://github.com/synth-laboratories/econ/tree/main/solutions/FE226/v1/), an AI-generated solution dated 21 December 2026 and labelled by them 'Lean checked, human review pending'; we have not checked their Lean file, gives, according to their write-up, the greatest polarization for every odd number of at least three and every prior. This includes all that is proved here and the cases that we had left open. Our answer came later, on 26 December 2026, and our search had missed it. Not counted as solved here.

# How far apart opinions can be among an odd number of people

How far can what people know drive their opinions apart, if their number is odd?

*Who asked.* Itai Arieli and Yakov Babichenko, A Population's Feasible Posterior Beliefs, [arXiv 2202.01846](https://arxiv.org/abs/2202.01846), version 1 of 3 February 2022, page 14, Section 4:

"For an odd number of agents, Proposition 2 provides asymptotically tight bounds when $n \to \infty$. It remains an open problem to provide the precise characterization of polarization for an odd number of agents."

*The answer.* For three people the greatest polarization is determined whatever they believed before. For any larger odd number $n$ it is $\mu(1-\mu)/4$, as for even numbers, if the common belief $\mu$ beforehand lies between $1/n$ and $1-1/n$. For $\mu$ nearer to $0$ or $1$ we have no answer; FE226 gives one.

*What it means for prices and markets.* People who start from the same belief, and who all draw the right conclusion from what they learn, can still end up far apart, because each learns something else. How far is a question about how much trade, or how much quarrel, information alone can cause. If people are split into two equal halves, one half can be told everything and the other nothing. With an odd number there are no equal halves, and it was not known whether this costs something. The theorem says that it mostly does not. Only if one answer is very likely beforehand can an odd number matter, and with three people it then does.

*An example with invented figures.* Three people think beforehand that a firm is sound with probability one half. Each gets private news, and the news is handed out in random order. If the firm is sound, their beliefs afterwards are $3/4$, $1$ and $1/2$ in three cases of four, and $1$, $1$ and $1/4$ in the fourth. If it is not, they are $0$, $1/2$ and $1/4$ in three cases of four, and $3/4$, $0$ and $0$ in the fourth. Each belief is right: among all who believe $3/4$, three in four are in the case of a sound firm. The spread of the three beliefs, measured by their variance, is $1/16=0.0625$ on average, and no news can make it larger. An example of the authors had $14/243$, about $0.0576$.

*The exact theorem.* There are two states, state $1$ has probability $\mu$, and there are $n$ people with any private information. Let $x_i$ be the probability of state $1$ given what person $i$ knows. Polarization is the mean of

$$
\frac{1}{n}\sum_i x_i^2-\left(\frac{1}{n}\sum_i x_i\right)^2.
$$

For every odd $n\ge 3$ and every $\mu$ from $1/n$ to $1-1/n$ its greatest value is $\mu(1-\mu)/4$. For $n=3$ it is

- $\frac{2\mu(1-\mu)(1+3\mu)}{9(1+\mu)^2}$ for $\mu\le 1/3$;
- $\frac{\mu(1-\mu)}{4}$ for $\mu$ from $1/3$ to $2/3$;
- $\frac{2\mu(1-\mu)(4-3\mu)}{9(2-\mu)^2}$ for $\mu\ge 2/3$.

*What it does not say.* For odd $n\ge 5$ and $\mu$ below $1/n$ or above $1-1/n$ the greatest value is not given. On paper we show that it is less than $\mu(1-\mu)/4$ if $\mu\lt 2/(n(n-1))$.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `Polar.three_agents` and `Polar.odd_agents`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/polarization-odd/Main.lean`. The figures of the example were computed apart from Lean, in exact fractions.

*Known before.* The notion, the bound $\mu(1-\mu)/4$ for every $n$ and its proof for even $n$ are the work of the authors. For odd $n$ they show that the greatest value is at least $1-1/n^2$ times this. Smolin and Yamashita, in a paper on another problem, also have the case of even numbers.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read the arXiv version, and looked at works that cite it, at later work on such beliefs, at the pages of the authors, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the version in the *Journal of Economic Theory* 215 (2024) and the proceedings of EC 2022. The words above are those of the arXiv version.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
