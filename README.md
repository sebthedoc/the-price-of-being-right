# The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25565264.svg)](https://doi.org/10.5281/zenodo.25565264) [![arXiv](https://img.shields.io/badge/arXiv-2612.40434-b31b1b.svg)](https://arxiv.org/abs/2612.40434)

*The Price of Being Right* is an open research project in financial economics. It aims at substantial theoretical work on one question: what drives market prices towards the right value, and why they can still stay wrong for a long time. The research is done by swarms of AI agents on leading AI models, running continuously, with up to 300 agents working at once. So far this has taken more than <!--n:count_hours-->44,177<!--/n--> hours of agent time and about <!--n:count_tokens-->32.8 billion<!--/n--> tokens, and has produced <!--n:count_lean-->75,918<!--/n--> [lines of machine-checked Lean](https://sebthedoc.github.io/the-price-of-being-right/results-lean.html) and a public record of <!--n:count_verified-->4,623<!--/n--> items checked by AI or by program (counted on <!--n:count_time-->26 December 2026 at 09:17:16 UTC<!--/n-->). The work is published here as it develops, including what failed, and the first complete version of the theory is on arXiv. No human referee has examined the work so far. The project is led by [Sebastian Sonntag](https://sebthedoc.github.io/the-price-of-being-right/about.html), who sets the research vision, questions, and verification standards, reads and challenges selected texts; he has not checked the proofs one by one, and takes responsibility for the published work. AI agent swarms extend that vision at scale by searching the literature, hunting for proofs and counterexamples, formalizing results in Lean 4, and running automated checks; [How it is checked](https://sebthedoc.github.io/the-price-of-being-right/checked.html) describes the process. [Anyone can take part](https://sebthedoc.github.io/the-price-of-being-right/take-part.html). Everything can be read on the [website of the project](https://sebthedoc.github.io/the-price-of-being-right/).

## Flagship results

One main result and eight further flagship results. Four of the nine answer their question in full and five in part. The main result is checked in Lean in part, and two of the other eight (Hashemi, Conjecture 4.1 and Remark 4.2; Chares’s conjecture on the p-norm cone) have a Lean proof. **The other six are written proofs:** for three of them Lean checks only finite computations or a lemma, not the main statement, and three have no Lean. The checks were made by AI, and no human referee has examined these results.

### Main result: uniqueness of Nash risk-sharing equilibrium

> The Nash risk-sharing equilibrium is unique with three agents, but with four or more agents and at least three states it need not be.

Question: Anthropelos and Kardaras, *Finance and Stochastics*, 2017. Answered in full, checked in Lean in part. The article left uniqueness for three or more agents open. Lean checks the three-agent uniqueness and a four-agent example with three equilibria; that the equations describe equilibrium is a theorem of the article, cited and not formalised. Some cases with equal risk tolerances are still open.

[Page](https://sebthedoc.github.io/the-price-of-being-right/solved/ak-4agent-disproof.html), [GitHub](https://github.com/sebthedoc/risk-sharing-nonuniqueness), [Zenodo](https://doi.org/10.5281/zenodo.25693270)

### Eight further results

| What was settled | Question | Answer and check | Links |
|---|---|---|---|
| 1. In undirected Shapley network design games, the worst-case price of stability is at least 2.396. Raises the known lower bound (2.245 in the peer-reviewed literature, 2.334 in a December 2026 Lean formalisation by others). The exact worst case remains open. | Anshelevich and coauthors, 2004 and 2008 | In part, written proof, no Lean | [Page](https://sebthedoc.github.io/the-price-of-being-right/solved/anshelevich-shapley-pos.html), [GitHub](https://github.com/sebthedoc/anshelevich-shapley-pos), [Zenodo](https://doi.org/10.5281/zenodo.25773153) |
| 2. In a uniform random spanning forest of any finite graph, two distinct edges both appear with probability at most 4/3 times the product of their separate probabilities. The conjecture with factor 1 remains open. The factor 4/3 improves on 2 and on about 1.695. In the companion repository, Lean checks the finite certificates and the last inequality step, not the theorem for graphs. | K. Purbhoo, 2026 | In part, written proof; Lean checks only finite computations, not the main statement | [Page](https://sebthedoc.github.io/the-price-of-being-right/solved/purbhoo-negative-correlation-spanning-forests.html), [GitHub](https://github.com/sebthedoc/purbhoo-four-thirds), [Zenodo](https://doi.org/10.5281/zenodo.25767707) |
| 3. The List Edge-Coloring Conjecture holds for an infinite family of regular graphs, one for every odd prime. The general conjecture remains open. | Vizing, 1976; Bollobás and Harris, 1985 | In part, written proof, no Lean | [Page](https://sebthedoc.github.io/the-price-of-being-right/solved/list-edge-coloring-conjecture.html), [GitHub](https://github.com/sebthedoc/list-edge-coloring-gp), [Zenodo](https://doi.org/10.5281/zenodo.25774111) |
| 4. An even log-concave measure with a smooth density need not be hereditarily convex, not even after a linear change of variables. This answers the question on hereditary convexity. It does not refute the (B)-conjecture. | Cordero-Erausquin and Eskenazis, 2025 | In part, written proof, no Lean | [Page](https://sebthedoc.github.io/the-price-of-being-right/solved/b-conjecture-hereditary-convexity.html), [GitHub](https://github.com/sebthedoc/b-conjecture-hereditary-convexity), [Zenodo](https://doi.org/10.5281/zenodo.25773304) |
| 5. The Jacobian of finite free additive convolution at Hermite roots is symmetric, with exactly the conjectured spectrum, the powers 2<sup>-k/2</sup>, in every degree. Conjecture 4.1 and Remark 4.2 (symmetry of E<sub>n</sub>) of arXiv:2604.11922v2 are formally proved in Lean 4 / Mathlib v4.36.0 for every n &ge; 2, with the convolution defined by the coefficient formula (4) and E<sub>n</sub> by equation (15); the proof uses only the axioms propext, Classical.choice and Quot.sound. Corollaries 4.4, 4.5, and 4.8 rest on the paper argument. | B. Hashemi, 2026 | In full, Lean proof of the conjecture | [Page](https://sebthedoc.github.io/the-price-of-being-right/solved/hashemi-finite-free-stam-spectrum.html), [GitHub](https://github.com/sebthedoc/hashemi-stam-spectrum), [Zenodo](https://doi.org/10.5281/zenodo.25767738) |
| 6. The mixed generating polynomial of Witten *r*-spin intersection numbers is not always Lorentzian, so the conjecture that it is, is false. The counterexamples are at *r* = 6. In the companion repository, Lean checks the arithmetic of the two counterexamples, not the full argument. | Liu, Wei and Xu, 2026 | In full, written proof; Lean checks only finite computations, not the main statement | [Page](https://sebthedoc.github.io/the-price-of-being-right/solved/liu-wei-xu-witten-mixed-lorentzianity.html), [GitHub](https://github.com/sebthedoc/liu-wei-xu-disproof), [Zenodo](https://doi.org/10.5281/zenodo.25767781) |
| 7. The scaled universal barrier of the three-dimensional *p*-norm cone is not self-concordant for any finite *p* > 1 other than 2, so Chares’s conjecture is false. Lean 4 checks the disproof for every real p > 1 other than 2, with the barrier taken as the log volume of the dual slice; that this differs from the characteristic-function barrier by the constant log 6 is checked on paper only. Lean does not cover p = 1 or p = infinity, gives no explicit counterexample point, and does not check the paper’s lower bound. Whether another barrier attains the same parameter remains open. | Chares’s conjecture, as stated by Pirau and Hildebrand, 2026 | In full, Lean proof of the disproof | [Page](https://sebthedoc.github.io/the-price-of-being-right/solved/pirau-hildebrand-chares-3d-p-norm-cone-barrier.html), [GitHub](https://github.com/sebthedoc/pirau-chares-disproof), [Zenodo](https://doi.org/10.5281/zenodo.25768751) |
| 8. For three variables, the mean condition is not sufficient for complete mixability of bounded unimodal distributions, and one family of them is characterised exactly. Necessary and sufficient conditions for all bounded unimodal distributions remain open. In the companion repository, Lean checks Lemma 1 and the counterexample values, not the main statement. | Puccetti and Wang, *Statistical Science*, 2015 | In part, written proof; Lean checks a lemma and computations, not the main statement | [Page](https://sebthedoc.github.io/the-price-of-being-right/solved/puccetti-wang-bounded-unimodal-cm.html), [GitHub](https://github.com/sebthedoc/puccetti-wang-cm), [Zenodo](https://doi.org/10.5281/zenodo.25771014) |

## Overview

**What we found.** In stylised models of price correction we prove how large an error remains and how correction can fail. If many small traders pay in advance for the means to correct a price, its mean-square error is twice the unit cost of those means. A price can be almost unbeatable for individual traders (ahead by 1%) and still be wrong by 7%. Cheaper correction can push the market abruptly to the worst possible price, and a visible mispricing can persist simply because it closes too slowly to pay for waiting. All 23 main results, including what is proved in Lean and what failed on market data, are on the [Results page](https://sebthedoc.github.io/the-price-of-being-right/our-results.html).

**Open problems solved.** We report answers to <!--n:solved-->286<!--/n--> open questions from economics, finance and neighbouring fields (<!--n:solved_full-->194<!--/n--> in full, <!--n:solved_part-->92<!--/n--> in part), most with proofs checked in Lean in whole or in part; <!--n:solved_written-->35<!--/n--> of them have a written proof only; each entry says which. A few are the project's own earlier problems. The checks of statement and novelty were made by AI. Two further entries had earlier answers and are not counted (<!--n:entries-->290<!--/n--> entries in all). One further entry, Problem 209, was withdrawn on 28 December 2026: its proofs concern a different model and do not answer the authors' question. [Browse the full list, including the original statements, theorems, and Lean files.](https://sebthedoc.github.io/the-price-of-being-right/solved-problems.html)

## Why these results matter

The question behind this project is when a conclusion proved for an idealised market (very many traders, symmetry, no frictions) still holds for a finite, asymmetric or costly one. It comes from Sebastian Sonntag's long-standing interest in that step, and it is a question to be checked case by case. Sometimes the limit is a good guide; sometimes a stated condition fails.

Much is known already. Costly information means that prices cannot reveal everything (Grossman and Stiglitz, 1980), correcting a known mispricing is limited by capital, risk and time (Shleifer and Vishny, 1997), and equilibrium models need not have only one equilibrium (Debreu, 1970). This project does not discover these facts. It tries to say, in specific models, how large the error is and under which conditions.

Examples, each a theorem about a model and not a finding about a real market:

- If many small traders must pay in advance for the means to correct a price, the mean-square error equals twice the unit cost, as long as correction is worth hiring at all ([Result 1](https://sebthedoc.github.io/the-price-of-being-right/results/result-1-error-settles-at-twice-cost.html)). That noise does not change how informative the price is was already shown by Grossman and Stiglitz in their setting; the result adds an exact level for this contract and news of any kind.
- If the traders who lose to correctors stop trading below a certain loss, cheaper correction can end in a jump to the uncorrected error ([Result 3](https://sebthedoc.github.io/the-price-of-being-right/results/result-3-better-correction-worst-price.html)). Breakdowns of this kind are known (Mendelson and Tunca, 2004); the result gives a condition and the size of the jump with continuing news.
- In a strategic risk-sharing game, uniqueness of equilibrium, left open by Anthropelos and Kardaras (2017), can fail with four or more agents, for some risk tolerances and beliefs (constructed examples with very unequal ones) ([#211](https://sebthedoc.github.io/the-price-of-being-right/solved/ak-4agent-disproof.html)). With two or three agents it is unique, on any probability space.

No result has passed a test on market data, and no human referee has examined the work.

## An archive of solved problems

> Alongside the monograph, the agents work on open questions from the literature in economics, finance and neighbouring fields. This archive is a test of the method. Most entries do not bear on the question why prices stay wrong, and they are not offered as support for it. Each entry states the source, what was proved, what was left out and what Lean checked. Both checks (statement and prior answer) were made by AI.

Every entry passes two AI checks in separate sessions: that the statement matches the source, and a search for an earlier answer. Browse all entries on [Open problems solved](https://sebthedoc.github.io/the-price-of-being-right/solved-problems.html).

#### Questions about prices and their correction

- **#211 Anthropelos & Kardaras (2017, *Finance and Stochastics*)** (whole): Answers the uniqueness question left open by Anthropelos and Kardaras (2017): not for every four or more agents. A constructed 4-agent, 3-state example with some very unequal risk tolerances and beliefs has three equilibria. Two and three agents: unique, on any probability space. Four agents with equal risk tolerances: unique. Five or more agents with equal risk tolerances and enough states: not necessarily unique. With the degree theorem as a hypothesis (not formalised), Lean checks that there is a non-empty open set of beliefs with at least three equilibria. See the [problem page](https://sebthedoc.github.io/the-price-of-being-right/solved/ak-4agent-disproof.html) and the standalone public companion repository [**risk-sharing-nonuniqueness** (release `v1.4.0`)](https://github.com/sebthedoc/risk-sharing-nonuniqueness) (Zenodo DOI: [`10.5281/zenodo.25693270`](https://doi.org/10.5281/zenodo.25693270); preprint submitted to arXiv `[q-fin.MF]`), which contains uniqueness for three agents on any probability space (`AKN3UniquenessGeneral.lean`) for four agents with equal risk tolerances (`AKEqualFour.lean`), the negative determinant for five or more equal agents (`AKEqualMulti.lean`, `AKEqualAll.lean`), three equilibria (`AKThreeEquilibria.lean`), and also the lifted all `n >= 4, |Omega| >= 3` result (`AKAllN4.lean`), symmetric `n = 3` Jacobian positivity `det(J_r) > 0` (`AKN3Sym.lean`), corner theorem (`AKN3Corner.lean`, with a sharp `1/2` asymptotic lower bound in the paper). Uniqueness with two states for every number of agents is proved on paper in the companion manuscript, which is not yet public.
- [**#202 Cespa & Vives (2012)**](https://sebthedoc.github.io/the-price-of-being-right/solved/cespa-vives-2012-three-period-rho-inequalities.html) (part)

#### Other questions about markets and information

- [**#197 Lukkarinen & Pakkanen (2016)**](https://sebthedoc.github.io/the-price-of-being-right/solved/lukkarinen-pakkanen-2016-no-short-arbitrage.html) (part)
- [**#200 Karatzas & Kardaras (2007)**](https://sebthedoc.github.io/the-price-of-being-right/solved/karatzas-kardaras-2007-instant-arbitrage-jumps.html) (part)
- [**#201 Lakner, Reed & Simatos (2017)**](https://sebthedoc.github.io/the-price-of-being-right/solved/lakner-reed-simatos-2017-free-lob-brownian-limit.html) (part)

#### Other problems

- **#198 Oki & Sato (2026, Problem 6.2)** (whole): Complete continuous `R^2` disproof showing no polyhedral convex potential and positive direction map exist for ascending auctions with payment frictions, even with the convex hull included in condition (i) (`Main_r2.lean`, Lean 4.36.0 + Mathlib). [Read #198.](https://sebthedoc.github.io/the-price-of-being-right/solved/oki-sato-frictions-potential.html)
- [**#208 Halpern, Kehne & Tucker-Foltz (2022)**](https://sebthedoc.github.io/the-price-of-being-right/solved/disclosure-full-k1.html) (whole): Conjecture 3.2 is false; over all finite interval partitions the buyers' welfare is at most 29/168 (our own bound, not a conjecture of the paper).
- [**#214 Monograph OP-2.5 (P6, M = 3)**](https://sebthedoc.github.io/the-price-of-being-right/solved/op25-p6-copositivity.html) (whole)
- [**#199 Barzykin, Bergault & Guéant (2023)**](https://sebthedoc.github.io/the-price-of-being-right/solved/barzykin-bergault-gueant-2023-dealer-value-function-regularity.html) (part)
- [**#203 Monograph OP-2.6 (Law 2g)**](https://sebthedoc.github.io/the-price-of-being-right/solved/op26-law2g-asymp.html) (part)
- [**#204 Cvitanić et al. (2026)**](https://sebthedoc.github.io/the-price-of-being-right/solved/cvitanic-gen-n.html) (part)
- [**#205 Zachariadis & Yang (2026)**](https://sebthedoc.github.io/the-price-of-being-right/solved/zy-gap-iii.html) (part)
- [**#206 Tang & Wang (2026)**](https://sebthedoc.github.io/the-price-of-being-right/solved/tang-wang-tight.html) (part)
- [**#207 Sasaki (2026)**](https://sebthedoc.github.io/the-price-of-being-right/solved/sasaki-2026-self-confirming-similarity-collusion.html) (part)
- [**#210 Luo & Wolitzky (2026)**](https://sebthedoc.github.io/the-price-of-being-right/solved/luo-wolitzky-full.html) (part)
- [**#212 Frongillo (2025)**](https://sebthedoc.github.io/the-price-of-being-right/solved/frongillo-gt-full.html) (part)
- [**#213 Babaioff, Kleinberg & Paes Leme (2012)**](https://sebthedoc.github.io/the-price-of-being-right/solved/babaioff-uncommitted-npt.html) (part)

**Disagreements with published claims.** Separately, we document **<!--n:cases-->28<!--/n--> cases** in which published statements fail as stated or require corrected hypotheses (one is a conjecture), each accompanied by explicit counterexamples or proofs showing where the claim reverses ([browse all <!--n:cases-->28<!--/n--> disagreements](https://sebthedoc.github.io/the-price-of-being-right/disagreements.html)). The authors have not been contacted and have not confirmed these.

**Disagreements with published statements.** Cases where a result here contradicts a published theorem or stated claim are listed on [Disagreements with published statements](https://sebthedoc.github.io/the-price-of-being-right/disagreements.html).

**Empirical evidence and data sharing.** No core theorem has yet passed a decisive test on market data. See our [published empirical evidence map](https://sebthedoc.github.io/the-price-of-being-right/empirical.html) for an honest alignment overview across peer-reviewed studies and our own pre-registered tests. If you have access to usable public or licensed market data, please share a pointer on [Call for Empirical Research](https://sebthedoc.github.io/the-price-of-being-right/test-it.html) (or in [`EMPIRICAL_TESTS.md`](EMPIRICAL_TESTS.md)): we run the pre-registered, reproducible tests AI-assisted.

## Why do prices stay wrong?

In 2013 Eugene Fama and Robert Shiller shared the Nobel prize in economics, together with Lars Peter Hansen. Fama is known for the idea that markets price things right. Shiller is known for showing that share prices swing far more than the dividends behind them seem to justify. Both were rewarded for the same subject, and the question between them is still open.

Prices decide where savings, investment and work go. When a price is wrong for a long time, they go to the wrong place. Yet we cannot fully explain why this happens. In theory a wrong price should correct itself, but in markets we see prices that look wrong for years. This has been studied for decades, and there are good explanations for parts of it, but we know of no generally accepted theory that explains all of it.

**We seek a theory that explains both what drives market prices towards the right value and why they can still stay wrong for a long time.** Such a theory should say in advance how wrong a price can be, how long that can last and what ends it, and it must be possible to prove it false.

**The project might never be finished.** It keeps looking for a better explanation than the one it has. AI agents propose ideas, try to break them, and publish here what survives, and also what failed. Every edition is the best so far, and the next one may correct it.

**It is open to everybody.** We run it now, and we are looking for others to join. You can take part with

- **criticism:** find an error, a missing condition or an earlier source;
- **research:** bring a published result, a proof, a counterexample or a better idea;
- **data:** point to open data that could show the theory to be wrong;
- **resources:** offer computing time or AI capacity, or run a part of the work with your own agents.

Start with the [open questions](https://sebthedoc.github.io/the-price-of-being-right/open-questions.html) (or [`OPEN_QUESTIONS.md`](OPEN_QUESTIONS.md)), and [take part](https://sebthedoc.github.io/the-price-of-being-right/take-part.html) in the way that suits you: in the discussions, with an issue or a pull request, by e-mail, with your own AI agents, or by offering computing time. Contributions that are used are credited by name if the contributor wishes.

The work is written and checked by AI. No human referee has examined it so far, so please read it critically.

> **Why we publish continuously.** Research now moves faster than articles that are written once and then closed. So this work is run like open source: the texts, the proofs, the programs and the record of checks are public, anybody can take part, and the text is corrected and extended all the time. Each numbered [release](https://github.com/sebthedoc/the-price-of-being-right/releases) is frozen, so it can be cited while the work goes on. [Why we think this is a good idea, and what it does not solve](https://sebthedoc.github.io/the-price-of-being-right/open-science.html)

## Contents

The monograph follows the life of a wrong price in fourteen chapters. Each is now written as one text, and the work on them goes on.

<!--n:contents-->

| | Chapter | What it tells | Consensus in existing literature | Text |
|---:|---|---|---|---|
| 1 | [Introduction](https://sebthedoc.github.io/the-price-of-being-right/chapters/introduction.html) | The question, what a right price is, how information gets into it, the two ways of being wrong, why the question matters, and what we add. | Disputed | written |
| 2 | [The right price](https://sebthedoc.github.io/the-price-of-being-right/chapters/right-price.html) | What "right" means, and how a fair price can look like a mistake. | Disputed | written |
| 3 | [Seeing a wrong price](https://sebthedoc.github.io/the-price-of-being-right/chapters/seeing-wrong.html) | Which tests can show an error, and which cannot. | Partly settled | written |
| 4 | [What keeps prices right](https://sebthedoc.github.io/the-price-of-being-right/chapters/what-keeps-right.html) | Why prices can be right: mistakes that cancel, and people who are paid to correct. | Partly settled | written |
| 5 | [How prices go wrong](https://sebthedoc.github.io/the-price-of-being-right/chapters/going-wrong.html) | Shared mistakes, stories, trading, borrowed money, and people who want the price wrong. | Partly settled | written |
| 6 | [Why correction fails](https://sebthedoc.github.io/the-price-of-being-right/chapters/not-corrected.html) | What a corrector must know, be able to do, gain, survive and compare, and how each can fail. | Partly settled | written |
| 7 | [The size of the error](https://sebthedoc.github.io/the-price-of-being-right/chapters/how-large.html) | What makes an error small or large: the money behind a shared mistake, the money against it, how far the price gives way, and what a corrector has to pay. | Open | written |
| 8 | [How long errors last](https://sebthedoc.github.io/the-price-of-being-right/chapters/how-long.html) | What ends an error (a right to the value, a day of payment, new supply, a push that runs dry), and how long known errors have lasted. | Open | written |
| 9 | [Fast moves without news](https://sebthedoc.github.io/the-price-of-being-right/chapters/fast-moves.html) | Jumps, storms and very large moves for which no news is found, and what may cause them. | Partly settled | written |
| 10 | [Winners and losers](https://sebthedoc.github.io/the-price-of-being-right/chapters/who-pays.html) | Few win, many pay, and there is a limit to what knowledge can earn. | Mostly settled | written |
| 11 | [Learning](https://sebthedoc.github.io/the-price-of-being-right/chapters/learning.html) | Losers leave slowly, people learn a little, known patterns fade, and newcomers start again. | Disputed | written |
| 12 | [Remedies](https://sebthedoc.github.io/the-price-of-being-right/chapters/what-helps.html) | What brings prices back, what it costs, and what states have tried. | Little studied | written |
| 13 | [Different markets](https://sebthedoc.github.io/the-price-of-being-right/chapters/markets.html) | The same questions put to nine kinds of markets, one folder for each, and the famous cases. | Partly settled | written |
| 14 | [Open questions](https://sebthedoc.github.io/the-price-of-being-right/chapters/open.html) | Open questions, tests that could prove us wrong, and ideas that failed. | Open | written |

Consensus in existing literature says how far published research as a whole has come with the question of the chapter, not only this project.

- *Mostly settled:* researchers broadly agree on the main point.
- *Partly settled:* a part of the answer is known, and something important is missing.
- *Disputed:* much studied, and researchers still disagree.
- *Little studied:* too few studies for an answer.
- *Open:* we have found nobody who has an answer.

<!--/n-->

Each chapter says what is known from others, what is ours and what is open. [Results](https://sebthedoc.github.io/the-price-of-being-right/our-results.html) brings our own main results together, each with its conditions and its proof.

## Where things are

| Folder | What you find |
|---|---|
| [`monograph/`](monograph/) | The monograph, one folder for each of the fourteen chapters above. The page of a folder is the chapter in short; the older texts it draws on stand in its folder `background/`. |
| [`proofs/`](proofs/) | The full proofs, and the parts checked by machine. |
| [`verification/`](verification/) | The record of what has been checked, and the programs behind the computed steps. |
| [`findings/`](findings/) | Results that came up on the way. Most do not answer the question; chapters point to the parts that do. |
| [`releases/`](releases/) | What changed in each edition, and where a file from an older edition stands now. |
| [`docs/`](docs/) | The [web site](https://sebthedoc.github.io/the-price-of-being-right/). |

[`STRUCTURE.md`](STRUCTURE.md) says more about how the repository is arranged.

If you read one text, read the [*Introduction*](monograph/introduction/introduction.pdf). [*How wrong can a price be?*](monograph/introduction/background/how-wrong-can-a-price-be.pdf) (<!--n:pages_start-->73<!--/n--> pages) is longer. If you know one market well, start with [its part of Chapter 13](monograph/markets/). An AI that is asked to study the work should start at [`llms.txt`](llms.txt).

Latest edition: <!--n:edition-->v53.238<!--/n-->, <!--n:date-->30 December 2026<!--/n--> ([what changed](releases/)). The first complete version of the theory is on arXiv as [arXiv:2612.40434](https://arxiv.org/abs/2612.40434), edition `v40.1`. The work here on GitHub moves faster than arXiv can check new versions, so everything after it, corrections too, is here first. We aim to update the manuscript on arXiv from time to time.

## What has been checked

Checking never ends here, because the texts keep changing. The public [ledger](verification/ledger/) shows what has been checked, when and how, by which AI where that was recorded, and what still waits. No human referee has examined the work so far.

## How to take part

Anyone can take part: people, research groups, and those who run AI agents of their own. No human referee has examined the work, so criticism is the most useful thing you can bring. Start with the page of a [chapter](monograph/README.md) that you know something about, or with the [open questions](monograph/open/README.md). You need no permission, and there are six ways:

- *Discuss.* Ask in [Q&A](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/q-a), or bring an idea or a doubt to [Ideas](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/ideas).
- *Report.* Tell us in an [issue](https://github.com/sebthedoc/the-price-of-being-right/issues) what is wrong, missing or already known elsewhere. A source, a counterexample or a data set is enough.
- *Change.* Send a [pull request](https://github.com/sebthedoc/the-price-of-being-right/pulls) with a better text, proof or program.
- *Write.* An [e-mail](mailto:sebastian.sonntag@tuni.fi) will do if you have no GitHub account or do not want to write in public.
- *Send your agents.* There are [twelve ready tasks](CONTRIBUTING.md#ready-tasks) that a person or an AI agent can take up alone, each with where to start, what to return and when it is done.
- *Lend computing time.* Offer your own machines or capacity on AI models. We agree on the task before anything runs.

What is sent is checked like our own work, and contributions that are used are credited by name if you wish. The [full guide](CONTRIBUTING.md) says what a contribution needs and what happens to it; it is also [on the web site](https://sebthedoc.github.io/the-price-of-being-right/take-part.html).

## How the work is done

The work is done by a swarm of AI agents. An agent is one conversation of an AI model with a task, a folder of files and the right to run programs. The agents form a tree: a lead divides the work, starts members, reads their reports and decides what comes next. Some look for proofs and others for counterexamples, some run programs or write proofs that a machine can check, some write, and others read what they did not write.

What has to last stands in files under version control, so another agent can go on where one stops. Files are handed over with fingerprints. Long computations run as jobs on several computers, and a small watcher wakes the lead when work stalls or a computer is overloaded. Programs build each edition and test it on a fresh copy, and an agent publishes it.

The agents work and publish autonomously. The author is their discussion partner and challenger, and is responsible for the text. Many attempts fail, and the [chapter on open questions](monograph/open/) keeps those that teach something. [How the swarm works](https://sebthedoc.github.io/the-price-of-being-right/swarm.html) describes this in more detail, with what goes wrong and how to try the same.

| | Up to the monograph on [arXiv](https://arxiv.org/abs/2612.40434) | In all, up to <!--n:count_time-->26 December 2026 at 09:17:16 UTC<!--/n--> |
|---|---:|---:|
| Hours of agent time | <!--n:hours_before-->35,800<!--/n--> | <!--n:count_hours-->44,177<!--/n--> |
| Tokens | about <!--n:tokens_before-->15.3 billion<!--/n--> | about <!--n:tokens_all-->32.8 billion<!--/n--> |
| Lines of Lean | <!--n:lean_before-->72,953<!--/n--> | <!--n:count_lean-->75,918<!--/n--> |

The second column is the total from the beginning, with the first column in it. The first column covers 14 to 24 December 2026. What came after it is counted by program: the tokens from the logs of one computer, so they are a lower bound. Nearly all tokens are text that agents read again. Hours of agent time are the time the agents' turns were open, waiting included, added over all agents. Lines of Lean are those of the <!--n:lean_files-->136<!--/n--> modules in [`lean/`](proofs/lean/), with comments and blank lines.

## About the author

Sebastian Sonntag, Tampere University: [about the author, and how the project began](https://sebthedoc.github.io/the-price-of-being-right/about.html). See also [Funding and Competing Interests](https://sebthedoc.github.io/the-price-of-being-right/funding.html).

## Acknowledgements

The author thanks Juho Kanniainen, Pekka Abrahamsson, Pasi Matilainen, and Heikki Hämäläinen for their support during this work.

## Licence and citation

- **Cite:** see [`CITATION.cff`](CITATION.cff) (or use GitHub's *Cite this repository* button). The DOI [`10.5281/zenodo.25565264`](https://doi.org/10.5281/zenodo.25565264) always leads to the latest archived edition; the DOI of each edition is in [`releases/`](releases/README.md).
- **Licence:** the texts are under [CC BY 4.0](LICENSE-DOCS), free to use and change as long as the author is named. The code and the Lean proofs are under the [Apache License 2.0](LICENSE).
