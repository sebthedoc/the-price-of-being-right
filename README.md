# The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25565264.svg)](https://doi.org/10.5281/zenodo.25565264) [![arXiv](https://img.shields.io/badge/arXiv-2612.40434-b31b1b.svg)](https://arxiv.org/abs/2612.40434)

*The Price of Being Right* is an open research project in financial economics. It aims at substantial theoretical work on one question: what drives market prices towards the right value, and why they can still stay wrong for a long time. The research is done by swarms of AI agents on leading AI models, running continuously, with up to 300 agents working at once. So far this has taken more than <!--n:count_hours-->44,177<!--/n--> hours of agent time and about <!--n:count_tokens-->32.8 billion<!--/n--> tokens, and has produced <!--n:count_lean-->75,918<!--/n--> [lines of machine-checked Lean](https://sebthedoc.github.io/the-price-of-being-right/results-lean.html) and a public record of <!--n:count_verified-->4,623<!--/n--> items checked by AI or by program (counted on <!--n:count_time-->26 December 2026 at 09:17:16 UTC<!--/n-->). The work is published here as it develops, including what failed, and the first complete version of the theory is on arXiv. No human referee has examined the work so far. The project is led by [Sebastian Sonntag](https://sebthedoc.github.io/the-price-of-being-right/about.html), who sets the research vision, questions, and verification standards, reviews key manuscripts, and takes responsibility for the published work. AI agent swarms extend that vision at scale by searching the literature, hunting for proofs and counterexamples, formalizing results in Lean 4, and running automated checks; [How it is checked](https://sebthedoc.github.io/the-price-of-being-right/checked.html) describes the process. [Anyone can take part](https://sebthedoc.github.io/the-price-of-being-right/take-part.html). Everything can be read on the [website of the project](https://sebthedoc.github.io/the-price-of-being-right/).

**What we found.** In exact models of price correction, we prove how wrong a market price must stay and why correction can fail. A price kept in line by paid traders carries a mean-square error equal to twice the cost of correcting it. A price can be almost unbeatable for individual traders (ahead by 1%) and still be wrong by 7%. Cheaper correction can push the market abruptly to the worst possible price, and a visible mispricing can persist simply because it closes too slowly to pay for waiting. All 23 main results, including what is proved in Lean and what failed on market data, are on the [Results page](https://sebthedoc.github.io/the-price-of-being-right/our-results.html).

**Open problems solved.** We have solved 202 published open problems in this field (147 in full and 55 in part), with Lean-checked proofs (plus 2 answered earlier by others, 204 entries total). [Browse the full list, including the original statements, theorems, and Lean files.](https://sebthedoc.github.io/the-price-of-being-right/solved-problems.html)

### Why these results matter

**The unifying theme.** This project grew out of Sebastian Sonntag's twenty-year mathematical critique of a common step in market-efficiency arguments: proving a result for idealized infinite, symmetric, or frictionless models and carrying the conclusion over to finite real markets without verifying the required conditions. Using AI-assisted research swarms and Lean 4 formal verification, we now have exact, machine-checked evidence showing where those guarantees fail. Once finite, asymmetric, or costly features enter (such as four or more agents with unequal risk tolerances, three or more states, price impact, learning dynamics, or positive correction costs), automatic uniqueness and efficiency can break down outright. Taken together, these theorems break the routine assumption that rational trade automatically yields a unique, right price, shifting the burden of proof to show which special conditions hold in practice.

**Why textbook intuition breaks down.** Introductory finance teaches that markets automatically pull prices to the right information-reflecting level. Our machine-checked results document three distinct ways that guarantee fails:
- **Prices can stay wrong or jump away:** with positive correction costs, error settles at twice the cost ([Result 1](https://sebthedoc.github.io/the-price-of-being-right/results/result-1-error-settles-at-twice-cost.html)), and cheaper correction can trigger an abrupt jump to the worst price ([Result 3](https://sebthedoc.github.io/the-price-of-being-right/results/result-3-better-correction-worst-price.html)).
- **The outcome can be unpredictable:** in strategic risk sharing ([#211](https://sebthedoc.github.io/the-price-of-being-right/solved/ak-4agent-disproof.html)), identical fundamentals support multiple distinct equilibria with sharply different state prices (`q0 = 0.372, 0.340, 0.131`).
- **Prices need not settle at all:** learning dynamics can lock into a persistent 2-cycle instead of converging ([#215](https://sebthedoc.github.io/the-price-of-being-right/solved/quint-weretka-2022-learning-cycle.html)).

The strongest results in this repository are complete proofs or refutations of published open problems (and core monograph problems), checked in Lean 4.36.0 with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Each entry passes two independent gates before publication: a statement audit checking fidelity to the source paper's definitions and a prior-answer search screening citing and related literature. To help readers distinguish headline contributions from narrower archive entries, the open-problem collection is organized into three significance tiers below and on the [Open problems solved](https://sebthedoc.github.io/the-price-of-being-right/solved-problems.html) page.

**Disagreements with published claims.** Separately, we document **8 cases** in which published theoretical statements fail as stated or require corrected hypotheses, each accompanied by explicit counterexamples or proofs showing where the claim reverses ([browse all 8 disagreements](https://sebthedoc.github.io/the-price-of-being-right/disagreements.html)).

#### 1. Flagship Breakthroughs

*Complete proofs or refutations of published open problems (and core monograph problems), machine-checked in Lean 4 without numerical gaps and cleared by both independent gates. Comparable in scope to strong specialty-journal articles or concise top-conference papers.*

- **#211 Anthropelos & Kardaras (2017, *Finance and Stochastics*, Whole):** Complete disproof of Nash risk-sharing uniqueness for `n >= 3` via an explicit 4-agent, 3-state CARA game with three pairwise distinct equilibria satisfying Propositions 3.5-3.6 (`AKDisproofFull.lean`, zero numerical gap). See the [problem page](https://sebthedoc.github.io/the-price-of-being-right/solved/ak-4agent-disproof.html) and the standalone public companion repository [**risk-sharing-nonuniqueness** (release `v1.0.1`)](https://github.com/sebthedoc/risk-sharing-nonuniqueness) (Zenodo DOI: [`10.5281/zenodo.25667410`](https://doi.org/10.5281/zenodo.25667410); preprint submitted to arXiv `[q-fin.MF]`), which also contains the lifted all `n >= 4, |Omega| >= 3` result (`AKAllN4.lean`), symmetric `n = 3` Jacobian positivity `det(J_r) > 0` (`AKN3Sym.lean`), corner theorem (`AKN3Corner.lean`, with a sharp `1/2` asymptotic lower bound in the paper), and a prose proof of `|Omega| = 2` uniqueness across all `n >= 2` (note: that prose theorem is not yet formalized in Lean).
- **#198 Oki & Sato (2026, Problem 6.2, Whole):** Complete continuous `R^2` disproof showing no polyhedral convex potential and positive direction map exist for ascending auctions with payment frictions, even with the convex hull included in condition (i) (`Main_r2.lean`, Lean 4.36.0 + Mathlib). [Read #198.](https://sebthedoc.github.io/the-price-of-being-right/solved/oki-sato-frictions-potential.html)
- **#215 Quint & Weretka (2022, Whole):** Complete refutation of Conjecture 1 (Idea 1 in the Jan 31, 2022 draft) on learning price impact with non-quadratic utility via an explicit 3-trader attracting 2-period cycle (`Main.lean`, standard axioms only). [Read #215.](https://sebthedoc.github.io/the-price-of-being-right/solved/quint-weretka-2022-learning-cycle.html)

> **Awaiting final verification (not counted as Whole yet):** **#214 Monograph OP-2.5 (P6, M = 3)** is currently published and counted as **Part** (unconditional `tau > 0` copositivity verified). Full-regime extensions `Main_OP25_WHOLE.lean` (6,107 lines) and `Main_strong_tau_pos.lean` (1,557 lines) compile cleanly with standard axioms and await final independent statement verification before any status upgrade. [Read #214.](https://sebthedoc.github.io/the-price-of-being-right/solved/op25-p6-copositivity.html)

#### 2. Major Partial Results & Sharp Bounds

*Substantial partial resolutions, sharp new bounds, or structural characterizations closing a major share of an open problem. Comparable to material for solid peer-reviewed journal or conference papers, especially when grouped by theme.*

- [**#208 Halpern, Kehne & Tucker-Foltz (2022)**](https://sebthedoc.github.io/the-price-of-being-right/solved/disclosure-full-k1.html): Unrestricted `k x 1 <= 29/168` iff dyadic Zeno, unrestricted `2 x 2 <= 11/64`, and live gated two-sided bound `U <= 533/2646 < 3/14` (an improved `13/72` bound awaits final gate record).
- [**#202 Cespa & Vives (2012)**](https://sebthedoc.github.io/the-price-of-being-right/solved/cespa-vives-2012-three-period-rho-inequalities.html), [**#204 Cvitanić et al. (2026)**](https://sebthedoc.github.io/the-price-of-being-right/solved/cvitanic-gen-n.html), [**#206 Tang & Wang (2026)**](https://sebthedoc.github.io/the-price-of-being-right/solved/tang-wang-tight.html), [**#207 Sasaki (2026)**](https://sebthedoc.github.io/the-price-of-being-right/solved/sasaki-2026-self-confirming-similarity-collusion.html).
- [**#197 Lukkarinen & Pakkanen (2016)**](https://sebthedoc.github.io/the-price-of-being-right/solved/lukkarinen-pakkanen-2016-no-short-arbitrage.html), [**#199 Barzykin, Bergault & Guéant (2023)**](https://sebthedoc.github.io/the-price-of-being-right/solved/barzykin-bergault-gueant-2023-dealer-value-function-regularity.html), [**#200 Karatzas & Kardaras (2007)**](https://sebthedoc.github.io/the-price-of-being-right/solved/karatzas-kardaras-2007-instant-arbitrage-jumps.html), [**#201 Lakner, Reed & Simatos (2017)**](https://sebthedoc.github.io/the-price-of-being-right/solved/lakner-reed-simatos-2017-free-lob-brownian-limit.html), [**#203 Monograph OP-2.6 (Law 2g)**](https://sebthedoc.github.io/the-price-of-being-right/solved/op26-law2g-asymp.html), [**#205 Zachariadis & Yang (2026)**](https://sebthedoc.github.io/the-price-of-being-right/solved/zy-gap-iii.html).
- [**#209 Anderson & Holmberg (2023/2024)**](https://sebthedoc.github.io/the-price-of-being-right/solved/affiliated-3x3.html), [**#210 Luo & Wolitzky (2026)**](https://sebthedoc.github.io/the-price-of-being-right/solved/luo-wolitzky-full.html), [**#212 Frongillo (2025)**](https://sebthedoc.github.io/the-price-of-being-right/solved/frongillo-gt-full.html), [**#213 Babaioff, Kleinberg & Paes Leme (2012)**](https://sebthedoc.github.io/the-price-of-being-right/solved/babaioff-uncommitted-npt.html).

#### 3. Full Archive

*Narrower special cases, supporting lemmas, verified counterexamples, and earlier whole/part solutions that complete the collection. Individually they are generally not standalone journal articles, but together they form a broad machine-checked research archive.* [Browse all 204 entries (202 solved + 2 earlier).](https://sebthedoc.github.io/the-price-of-being-right/solved-problems.html#archive)

**Disagreements with published statements.** Cases where a result here contradicts a published theorem or stated claim are listed on [Disagreements with published statements](https://sebthedoc.github.io/the-price-of-being-right/disagreements.html).

**Call for empirical tests.** Because no core theorem has yet passed a decisive test on market data, researchers with market data are warmly invited to test and try to refute the prepared predictions on [Call for Empirical Tests](https://sebthedoc.github.io/the-price-of-being-right/test-it.html) (or in [`EMPIRICAL_TESTS.md`](EMPIRICAL_TESTS.md)).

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

Latest edition: <!--n:edition-->v53.81<!--/n-->, <!--n:date-->26 December 2026<!--/n--> ([what changed](releases/)). The first complete version of the theory is on arXiv as [arXiv:2612.40434](https://arxiv.org/abs/2612.40434), edition `v40.1`. The work here on GitHub moves faster than arXiv can check new versions, so everything after it, corrections too, is here first. We aim to update the manuscript on arXiv from time to time.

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
