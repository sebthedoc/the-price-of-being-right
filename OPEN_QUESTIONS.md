# Master List of Open Questions and Goals

**Generated: 26 December 2026, 17:26:00 UTC | Edition v53.79**

This is the master list of open problems, partial proofs, Lean walls, and empirical tasks in *The Price of Being Right*. It is structured so that human researchers **or** AI agents can pick any item directly and begin work immediately.

Counts in Edition v53.79: **Tier 1:** 8 grand open goals | **Tier 2:** 66 major unsolved problems, partial proofs, and Lean walls | **Tier 3:** 30 specific literature problems from the checked pool | **Tier 4:** 13 empirical, verification, and formalization tasks.

Interactive web version with search and tier filters: [open-questions.html](https://sebthedoc.github.io/the-price-of-being-right/open-questions.html)

## Table of contents

- [Tier 1: Grand open goals](#tier-1-grand-open-goals)
- [Tier 2: Major unsolved problems, partial proofs, and Lean walls](#tier-2-major-unsolved-problems-partial-proofs-and-lean-walls)
- [Tier 3: Specific open problems from literature (checked pool)](#tier-3-specific-open-problems-from-literature-checked-pool)
- [Tier 4: Empirical testing, journal-version checks, and formalization tasks](#tier-4-empirical-testing-journal-version-checks-and-formalization-tasks)
- [How to pick up a problem (for humans and AI agents)](#how-to-pick-up-a-problem-for-humans-and-ai-agents)

> Note on scope: Items already solved and published appear on [Open problems solved](https://sebthedoc.github.io/the-price-of-being-right/solved-problems.html). Contradictions with stated published theorems are recorded neutrally on [Disagreements](https://sebthedoc.github.io/the-price-of-being-right/disagreements.html). Only public, verified open or partial items are listed below; dropped, duplicate, answered, and out-of-scope candidates are omitted.

## Tier 1: Grand open goals

### T1-1. Unified predictive theory of error size and duration

- **Status:** Open | **Where:** [Ch. 1, 7, 8, 14](https://sebthedoc.github.io/the-price-of-being-right/chapters/open.html)
- **Question:** Can a single falsifiable theory predict beforehand how large a real market mispricing becomes and how long it lasts, covering both hidden errors (known only to informed traders) and visible errors (obvious from public information)? The project currently has separate results for hidden errors and for visible mistakes that fade on their own, with no theorem carrying results across both.
- **What counts as a solution:** A unified model or theorem with non-trivial, independently measurable inputs that yields falsifiable ex-ante predictions for both error size and duration across market types.
- **Reference:** Monograph Chapters 7, 8, and 14 (monograph/open/README.md, Questions 1 and 5).

### T1-2. Decisive real-market tests of the 23 main results

- **Status:** Open | **Where:** [Ch. 3, 7, 8, 14](https://sebthedoc.github.io/the-price-of-being-right/test-it.html)
- **Question:** Has any core theorem of this project passed a decisive, pre-specified test on real market data? So far, none has. One closing-speed prediction was refuted on closed-end funds (ledger V-00044), several prepared suites failed or were inconclusive, and causal empirical tests remain open.
- **What counts as a solution:** An out-of-sample, pre-specified empirical test using independently measured inputs, a plain rival benchmark, and public reproduction code, reporting confirmations and refutations equally.
- **Reference:** EMPIRICAL_TESTS.md, verification/predictions/, and docs/test-it.html.

### T1-3. Complete Lean 4 formalization of the 23 main results

- **Status:** Partial | **Where:** [Proofs & Ledger](https://sebthedoc.github.io/the-price-of-being-right/our-results.html)
- **Question:** All 23 main results now have Lean 4.36-checked math (1 full: Result 4; 21 core-checked with documented unformalized bridges; 1 core-checked mathematically but refuted on data: Result 8). The remaining 22 theorems still rely on continuous-time stochastic calculus, PDE/viscosity theory, or measure-theoretic bridges not yet in Mathlib. Closing those formalization gaps would remove remaining paper-only proof steps.
- **What counts as a solution:** Lean 4 proofs compiling with zero sorry, zero native_decide, standard axioms only (propext, Classical.choice, Quot.sound), plus a concrete nonvacuous witness.
- **Reference:** docs/our-results.html, docs/results-lean.html, and verification/ledger/TABLE.md.

### T1-4. Can visible-error correction stop endogenously when crowds follow prices?

- **Status:** Open | **Where:** [Ch. 6, 14](https://sebthedoc.github.io/the-price-of-being-right/chapters/not-corrected.html)
- **Question:** Can correction stop for a public mispricing sustained by mistaken trend-followers when forward-looking arbitrageurs enter and exit freely and pay running holding costs? Existing simulations (De Grauwe and Grimaldi, 2004; Boehl and Hommes, 2025) use fixed rule-switching or past-profit selection rather than free entry with forward-looking payoffs.
- **What counts as a solution:** Either a theorem proving endogenous breakdown of correction under free entry, forward-looking arbitrageurs, carrying costs, and trend-following noise, or an impossibility proof ruling it out.
- **Reference:** monograph/open/README.md (Question 4) and docs/chapters/not-corrected.html.

### T1-5. How wrong are real prices in practice (factor-of-two benchmark)?

- **Status:** Open | **Where:** [Ch. 3, 7, 14](https://sebthedoc.github.io/the-price-of-being-right/chapters/how-large.html)
- **Question:** How often is a real market price off from realized or ex-post fundamental value by at least a factor of two? Separating true mispricing from ex-post cash-flow surprise remains a central measurement gap.
- **What counts as a solution:** A reproducible, pre-specified count over a defined class of claims whose terminal value is observed later, with explicit separation of surprise from error and confidence intervals.
- **Reference:** monograph/open/README.md and docs/chapters/how-large.html (Section 7.5).

### T1-6. Measuring arbitrage capital and mistake correlation directly

- **Status:** Open | **Where:** [Ch. 4, 5, 7, 14](https://sebthedoc.github.io/the-price-of-being-right/chapters/what-keeps-right.html)
- **Question:** Two core inputs are missing from published data: (a) how much capital stands ready to correct a named mispricing before it opens, what it pays, and how fast new capital arrives; and (b) how correlated investor mistakes are, weighted by money, across a boom-bust cycle.
- **What counts as a solution:** Direct pre-event capital inventories from public filings/lenders/brokers, or an investor-holdings panel linked with expectations through at least one boom and validated on synthetic data.
- **Reference:** monograph/open/README.md (Questions 2 and 3).

### T1-7. Birth, persistence, and death of extreme mispricings (bubbles)

- **Status:** Open | **Where:** [Ch. 5, 8, 9](https://sebthedoc.github.io/the-price-of-being-right/chapters/going-wrong.html)
- **Question:** Why do extreme prices appear only sometimes, why do they persist when many participants openly call them absurd, and what ends them (age, size, new supply, capital exhaustion, or belief collapse)? Related puzzles include excess volatility without news, volatility clustering, square-root price impact, persistent flow impact, and high trading volume.
- **What counts as a solution:** Pre-specified causal tests or exact equilibrium models explaining birth, survival hazard, and termination triggers that distinguish competing explanations before the outcome is known.
- **Reference:** monograph/open/README.md and previous docs/open-questions.html.

### T1-8. Upper bounds on hidden errors and whether markets learn across booms

- **Status:** Open | **Where:** [Ch. 3, 11, 12, 14](https://sebthedoc.github.io/the-price-of-being-right/chapters/learning.html)
- **Question:** Can a hidden mispricing be bounded from above using only public price and order-flow records (when fundamental variance is unknown and private signals may never reveal themselves)? And do mistaken investors learn, do losers exit permanently, and which policy remedies consistently reduce errors across repeated booms?
- **What counts as a solution:** Identification bounds stating the minimal extra observables needed to upper-bound hidden errors, plus account-level evidence tracking the same traders across two booms.
- **Reference:** monograph/open/README.md (Questions 6 and 7) and Chapter 11 (learning).

## Tier 2: Major unsolved problems, partial proofs, and Lean walls

These are high-priority unsolved or partially solved problems from our own theory and from published literature, including proofs currently complete on paper but facing a Lean 4 / Mathlib wall or waiting on a paywalled journal version.

### T2-OWN-1. Nonlinear equilibria in dispersed-information price correction

- **Status:** Open | **Chapter:** Ch. 6
- **Source:** The Price of Being Right, Chapter 6 (Sec. 6.4.1 and 6.7); Hard to beat and still wrong (Sec. 3-4).
- **Already done:** Equilibrium properties are proved for linear strategies proportional to each trader's private signal.
- **Still open:** Whether nonlinear equilibria exist in the same model and whether they leave strictly less pricing error.

### T2-OWN-2. Crowd learning threshold: sharp falls versus slow falls

- **Status:** Open | **Chapter:** Ch. 6
- **Source:** The Price of Being Right, Chapter 6 (Sec. 6.3.5 and 6.7); When correctors end their own pay (Sec. 6).
- **Already done:** Model theorem shows visible errors can persist if arbitrageurs absorb the large fall that would teach the crowd.
- **Still open:** Empirical or experimental test comparing sharp versus slow falls of equal total size, and an extension to trend-following buyers.

### T2-01. Brunnermeier and Sannikov: uniqueness of Markov equilibrium

- **Status:** Paper proof / Lean wall | **Chapter:** Ch. 13
- **Source:** M. K. Brunnermeier and Y. Sannikov, A Macroeconomic Model with a Financial Sector, AER 2014 (Oct 2012 WP).
- **Already done:** Paper proof of non-uniqueness for the Oct 2012 numerical example (analytic part of 12 Lean files passes).
- **Still open:** Full formalization of the step from ODE solution to equilibrium (Mathlib lacks stochastic integrals).

### T2-02. De Meyer and Fournier (2017): risk-averse CMMV equilibria (Q1 solved; Q2 open)

- **Status:** Q1 solved (Lean 4.36); Q2 open | **Chapter:** Ch. 7
- **Source:** B. De Meyer and G. Fournier (2017), risk-averse continuous-time market model with asymmetric information (`arXiv:1701.03341v1`, Section 10, PDF p. 33).
- **Already done:** Q1 is solved and verified in Lean 4.36 (`proofs/open-problems-solved/demeyer-fournier-2017-risk-averse-cmmv-all-equilibria/Q1Complete.lean`, 15/15 standard axioms, zero `sorry` or `native_decide`; published as [Problem 196 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/demeyer-fournier-2017-risk-averse-cmmv-all-equilibria.html)).
- **Still open:** Only Q2 (general price-based mechanisms), which is not formally defined in print.

### T2-03. Assa (2026): six-state common-prior worst-case VaR representation

- **Status:** Paper proof / Lean wall | **Chapter:** Ch. 13
- **Source:** H. Assa, Choquet quantiles: minimal axioms, worst-case representations and risk sharing, arXiv:2612.33680v1 (2026).
- **Already done:** Self-contained proof on paper with exact certificate verification (read independently).
- **Still open:** Kernel-scale Lean 4 verification without native_decide (~1.6 MB certificates, 1,173 downsets, 3,165 Farkas leaves).

### T2-04. Fontana, Jeanblanc, and Song (2014): explicit arbitrage before honest time

- **Status:** Paper proof / Lean wall | **Chapter:** Ch. 3
- **Source:** C. Fontana, M. Jeanblanc, and S. Song, Finance and Stochastics 18(3), 2014 (arXiv:1312.2433).
- **Already done:** Explicit construction W = U exp(A) proved on paper and checked by independent readers.
- **Still open:** Lean formalization blocked by Mathlib 4.36 gap (no continuous-time general theory of processes or stochastic calculus); also check Aksamit-Jeanblanc (2017) Sec. 5.8.

### T2-05. Barzykin, Bergault, and Gueant (2023): dealer value-function regularity

- **Status:** Part solved (Lean 4.36 + Mathlib; full PDE open) | **Chapter:** Ch. 12
- **Source:** A. Barzykin, P. Bergault, and O. Gueant, Mathematical Finance 33(1), 41-79 (2023), arXiv:2106.06974v6, p. 21.
- **Already done:** **Part solved in v53.71 as [Problem 199 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/barzykin-bergault-gueant-2023-dealer-value-function-regularity.html):** Lean 4.36 + Mathlib proves the continuous-R barrier, stationary-ODE (`k = 0, lambda_0 = 0`), and terminal-corner regularity failures (standard axioms only); monotone Lax-Friedrichs `exp4` refinement (`N = 200..1600`) confirms the smooth-baseline sonic-point artifact.
- **Still open:** Formalizing or proving the full finite-horizon `(HJ)` PDE with `k > 0`, `lambda_0 > 0`, cutoff `zeta`, and nonlocal jump integral `J[u]` (and a comparison-principle link to `theta`); published MF 2023 PDF unread.

### T2-06. Qian and Li (2026): transaction-cost consumption boundary monotonicity

- **Status:** Partial Lean | **Chapter:** Ch. 7
- **Source:** Qian and Li (2026), proportional transaction costs, doi:10.1007/s11579-026-00415-8.
- **Already done:** Buy boundary monotonicity for all gamma in (0, 1) proved on paper; Lean comparison lemmas pass under NazarovMaxPrinciple hypothesis.
- **Still open:** Instantiating Nazarov maximum principle in Lean (Mathlib parabolic Sobolev/ABP gap), sell boundary for gamma < 0, and reading the published journal version.

### T2-07. Lakner, Reed, and Simatos (2017): free limit order book Brownian limit

- **Status:** Part solved (pure Lean 4.36 core; analytic bridge on paper) | **Chapter:** Ch. 9
- **Source:** P. Lakner, J. Reed, and F. Simatos, Stochastic Systems 7(2), 342-373 (2017), arXiv:1312.2340v3, Section 6, pp. 48-49.
- **Already done:** **Part solved in v53.71, upgraded in v53.73 as [Problem 201 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/lakner-reed-simatos-2017-free-lob-brownian-limit.html):** pure Lean 4.37.1 (`Main_r2.lean`, commit `984a19509`) adds upper-side structural bounds for `lastPrice`/`reset0` and parametric unbounded-gap families, with 67,200 simulated paths (`N = 160k..200k`).
- **Still open:** Formalizing the continuous-time Poissonization, Donsker, Levy, Skorokhod `J_1`/vague-topology, and Gaussian Portmanteau bridge in Lean; proving (beyond numerical simulation) the other five empty-book conventions.

### T2-08. Jarrow and Larsson (2014): constrained equilibrium with strict local martingale

- **Status:** Paper proof | **Chapter:** Ch. 5
- **Source:** R. A. Jarrow and M. Larsson, SIAM J. Financial Math. 6(1), 804-824 (2015), arXiv:1401.1851v1, Sec. 6, Q(ii).
- **Already done:** YES answer constructed on paper and checked by independent readers.
- **Still open:** Lean formalization of the continuous-time stochastic process; verify against Jarrow-Larsson (2018, 2020) which were unread.

### T2-09. Jarrow and Larsson (2014): converse from true martingale ZS to ND_C

- **Status:** Partial paper proof | **Chapter:** Ch. 5
- **Source:** R. A. Jarrow and M. Larsson, SIAM J. Financial Math. 6(1), 804-824 (2015), arXiv:1401.1851, Sec. 6, Q(iii).
- **Already done:** First half (converse) refuted on paper using the Q(ii) market plus cash; checked by second reader.
- **Still open:** Second half of Q(iii) stays open; Lean formalization and check of Jarrow-Larsson (2020) pending.

### T2-10. Quint and Weretka (2022): learning price impact with non-quadratic utility

- **Status:** Solved (Whole, v53.78) | **Chapter:** Ch. 13
- **Source:** D. Quint and M. Weretka, Slope-Takers in Anonymous Markets (Jan 2022 draft; GRAPE WP 64), Sec. 3.2, p. 10.
- **Already done:** **Solved in v53.78 as [Problem 215 (Whole)](https://sebthedoc.github.io/the-price-of-being-right/solved/quint-weretka-2022-learning-cycle.html):** explicit 3-trader counterexample with an attracting 2-period price-impact learning cycle `A = (3, 3, 6) <-> B = (3, 3, 2)` and log-space contraction factor `<= 4/5` per period, formalized in Lean 4.36 + Mathlib (standard axioms only, independent statement check PASS, no prior answer found).
- **Still open:** Extending the proof to globally DARA utilities, homogeneous traders, or global attraction from all of `R_+^3`, and checking the paywalled *AEJ:Micro* 2023 version.

### T2-11. Carre, Collin-Dufresne, and Gabriel (2022): Kyle model with penalties and Gaussian noise

- **Status:** Hold / Partial | **Chapter:** Ch. 12
- **Source:** S. Carre, P. Collin-Dufresne, and F. Gabriel, Insider trading with penalties, arXiv:1809.07545v1, fn. 10, p. 48; JET 203 (2022) 105461.
- **Already done:** Existence proved and Lean-verified for the 2018/2021 wording; bounded-orders existence also written on paper.
- **Still open:** On hold until the published JET 203 (2022) text is read; unbounded orders and uniqueness remain open.

### T2-12. Ostrovsky (2012): destructive equilibria existence and Theorem 6

- **Status:** Hold / Partial Lean | **Chapter:** Ch. 4
- **Source:** M. Ostrovsky, Information aggregation in dynamic markets with strategic traders, Econometrica 80(6), 2613 (2012).
- **Already done:** Paper proof of existence for n >= 3; OnePeriod.lean passes with zero sorry and Assemble.lean is drafted.
- **Still open:** Finish Lean assembly (Targets2, GameTargets) and settle the second printed question (whether Theorem 6 holds for such sequences).

### T2-13. Ostrovsky (2012): generic prior, non-separable security, aggregating equilibrium

- **Status:** Wall / Open | **Chapter:** Ch. 4
- **Source:** M. Ostrovsky, Econometrica 80(6), 2615 (2012).
- **Already done:** Separate mixed-MSR sub-question is already solved (problem #193). Numerical exploration done for discount factor 1/10 near uniform prior.
- **Still open:** Does an equilibrium of Gamma-MSR exist in which information aggregates with probability 1 for generic priors and non-separable securities?

### T2-14. Cespa and Vives (2012): three-period dynamic trading inequalities

- **Status:** Part solved (exact-rational Poincare-Miranda edge-sign certificate in Lean 4.36 + Mathlib) | **Chapter:** Ch. 7
- **Source:** G. Cespa and X. Vives, Dynamic Trading and Asset Prices: Keynes vs. Hayek, REStud 79(2), 539-580 (2012); IESE WP-716.
- **Already done:** **Part solved in v53.72 and upgraded in v53.78 as [Problem 202 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/cespa-vives-2012-three-period-rho-inequalities.html):** original `Main.lean` certifies pole-free algebraic lemmas and interior Poincare-Miranda edge signs at `(beta=4/5, tau^2=1/100)`. Companion `Main_ivt.lean` (v53.78, commit `95c8dc48b`, 5/5 std axioms) proves via exact-rational nested `intermediate_value_Icc` brackets over `R` two distinct positive linear equilibria strictly inside Footnote 23's simulation box `(1/10, 2, 1/10, 0, 0, 10, 3, 9/10)`, one with `rho_1 < rho_2` and `alpha_{P1} < alpha_{E1}`, and a second with `rho_1' > rho_2' > 1` and all `lambda_n' > 0`.
- **Still open:** Global `N = 3` existence of linear equilibria with heterogeneous information and `tau_delta^{-1} > 0`, checking `Upsilon_11` and `Upsilon_21` against the final Oxford Academic PDF, and Lean certification of the Round-1 `lambda_2 < 0` and 5-equilibrium witnesses. (`rho_2 >= 1` is not refuted.)

### T2-15. Karatzas and Kardaras (2007): instant arbitrage in the presence of jumps

- **Status:** Part solved (paper proof for 1D sub-class; pure Lean 4.36 discrete core) | **Chapter:** Ch. 3
- **Source:** I. Karatzas and C. Kardaras, Finance and Stochastics 11(4), 447-493 (2007), arXiv:0803.1877, Remark 3.17, pp. 26-27.
- **Already done:** **Part solved in v53.71, upgraded in v53.73 as [Problem 200 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/karatzas-kardaras-2007-instant-arbitrage-jumps.html):** negative answer on paper for 1D quasi-left-continuous semimartingales with uniform two-sided jump-support lower bounds; upgraded to continuous-R Mathlib (`Main_r2.lean`, commit `3131305d3`, 14/14 std axioms) with singular `L^1` Gronwall uniqueness, `s^(-1/2)` drift specialization, and 4 real witnesses.
- **Still open:** Formalizing continuous-time stochastic calculus in Lean; general Remark 3.17 for non-quasi-left-continuous processes with predictable jumps or singular characteristics, vanishing jump sizes, and multidimensional markets (`d > 1`).

### T2-16. Lukkarinen and Pakkanen (2016): no-short arbitrage for non-semimartingales

- **Status:** Part solved (Lean 4.36); full characterization open | **Chapter:** Ch. 3
- **Source:** J. Lukkarinen and M. S. Pakkanen, Arbitrage without borrowing or short selling?, *Mathematics and Financial Economics* 11(3), 263-274 (2017), arXiv:1604.07690v2, Open Question 2.14, p. 7.
- **Already done:** Partial negative result verified in Lean 4.36 (`proofs/open-problems-solved/lukkarinen-pakkanen-2016-no-short-arbitrage/Main.lean`, 129/129 standard axioms, zero `sorry` or `native_decide`; published as [Problem 197 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/lukkarinen-pakkanen-2016-no-short-arbitrage.html)): an explicit continuous positive deterministic process on [0, 1] refutes zero quadratic variation and finite p-variation (p > 1) as sufficient conditions excluding finite-variation arbitrage without borrowing or short selling.
- **Still open:** Full characterization for general positive continuous non-deterministic, non-anticipating processes remains open.

### T2-17. Lambert, Ostrovsky, and Panov (2018): multiperiod linear equilibrium (general)

- **Status:** Hold / Partial Lean | **Chapter:** Ch. 7
- **Source:** N. Lambert, M. Ostrovsky, and M. Panov (2018), p. 1123.
- **Already done:** Lean passes for small discount factors with independent noise and maker's signal kept.
- **Still open:** On hold pending reading of Bernhardt and Miao (2004, JF 59(1), 339-390); general discount factors and correlated noise remain open.

### T2-18. Barberis and Huang (2008): equilibrium with very many skewed securities

- **Status:** Open | **Chapter:** Ch. 5
- **Source:** N. Barberis and M. Huang, AER 98(5), 2088, fn. 9 (2008).
- **Already done:** Form characterized numerically for N <= 10 in the published paper.
- **Still open:** Prove or refute that for very large N at the paper's parameters, the equilibrium switches to the single-long/N-1-short form without an all-short group.

### T2-19. Brunnermeier and Pedersen (2009): t=0 margins and illiquidity with informed financiers

- **Status:** Open | **Chapter:** Ch. 4
- **Source:** M. K. Brunnermeier and L. H. Pedersen, Market Liquidity and Funding Liquidity, RFS 22(6), 2201-2238 (2009), Sec. 5, p. 26.
- **Already done:** Demonstrated numerically by the authors via liquidity risk between t=0 and t=1.
- **Still open:** Analytic proof or counterexample for positive relation between t=0 margins and illiquidity when financiers are fully informed.

### T2-20. Graewe and Horst (2017): absence of round trips in optimal liquidation

- **Status:** Solved | **Chapter:** Ch. 12
- **Source:** P. Graewe and U. Horst, Optimal Trade Execution with Instantaneous Price Impact and Stochastic Resilience, arXiv:1611.03435v4, Sec. 6 (2017).
- **Already done:** Solved as Problem 246 in `OPEN_PROBLEMS_SOLVED.md`: under Assumption 2.1 the optimal rate need not be non-negative (Lean).
- **Still open:** Conditions that guarantee a non-negative rate.

### T2-21. Rochet and Vila (1991): Kyle uniqueness with risk-averse market makers

- **Status:** Hold / Open | **Chapter:** Ch. 7
- **Source:** J.-C. Rochet and J.-L. Vila, MIT WP 3318-91 (May 1991), pp. 21 and 27.
- **Already done:** Open question stated in the working paper; literature check incomplete.
- **Still open:** Check published version and nearby papers first, then settle whether uniqueness in one-period Kyle with limit orders survives risk-averse market makers.

### T2-22. Rosu (2009): welfare effect of new order arrivals in rigid LOB equilibrium

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** I. Rosu, A Dynamic Model of the Limit Order Book, RFS 22(11), 4601, 4624-4626 (2009).
- **Already done:** Second literature search clear; sign convention verified from RFS p. 4606.
- **Still open:** Check whether buyers gain less than sellers lose (f_{m,n} - f_{m+1,n} > g_{m,n} - g_{m+1,n}) across admissible parameters.

### T2-23. Mayerhofer (2024): shadow price optimality under discounted local mean-variance

- **Status:** Open | **Chapter:** Ch. 7
- **Source:** E. Mayerhofer, Almost Perfect Shadow Prices, arXiv:2401.00970v2, p. 13, problem 1 (2024).
- **Already done:** Problem formulation verified; numerical search underway.
- **Still open:** Whether replacing the equivalent safe rate by discounted infinite-horizon local mean-variance makes the candidate shadow price exactly optimal.

### T2-24. Banerjee and Green (2015): infinite-horizon equilibrium with persistent types

- **Status:** Open | **Chapter:** Ch. 4
- **Source:** S. Banerjee and B. Green, Signal or noise?, JFE 117(2), 398-423 (2015), p. 408, fn. 21.
- **Already done:** Status search done; proved for i.i.d. types and numerically verified for persistent types in the paper.
- **Still open:** Prove existence (and signal revelation) of the infinite-horizon fixed-point equilibrium when trader types follow a persistent symmetric Markov chain.

### T2-25. Banerjee and Breon-Drish (2020): mixed-strategy information acquisition

- **Status:** Open | **Chapter:** Ch. 7
- **Source:** S. Banerjee and B. Breon-Drish, JFE 138, Sec. 4.2, p. 470 (2020).
- **Already done:** Obstacles documented; linear closed form is lost when the maker does not know whether the trader is informed.
- **Still open:** Prove no mixed-strategy acquisition when time between rounds is small, and no pure-strategy acquisition after t=0 without Assumption 1.

### T2-26. Barlevy and Veronesi (2003): upward-sloping demand with other noise distributions

- **Status:** Hold / Partial Lean | **Chapter:** Ch. 9
- **Source:** G. Barlevy and P. Veronesi, Rational Panics and Stock Market Crashes, JET (2003).
- **Already done:** Exact Unif[0,6] equilibrium constructed with 5 Lean theorems passing on key steps.
- **Still open:** Paused until the printed JET article can be verified; general noise-distribution claim and full measure-theoretic Bayes step remain open.

### T2-27. Hann-Caruthers, Martynov, and Tamuz (2018): Gaussian sequential learning upper bound

- **Status:** Solved | **Chapter:** Ch. 11
- **Source:** W. Hann-Caruthers, V. V. Martynov, and O. Tamuz, JET 173, 383-409 (2018), arXiv:1707.02689v3, Sec. 4, p. 11.
- **Already done:** Solved as Problem 244 in `OPEN_PROBLEMS_SOLVED.md`. The exact order of p_t is exp(-(2√2/σ) √(log t)): there are positive constants C1 and C2, depending on σ, with C1 exp(-(2√2/σ) √(log t)) ≤ p_t ≤ C2 exp(-(2√2/σ) √(log t)) for all large t. Lean.
- **Still open:** The constants are not computed, and whether p_t divided by the exponential has a limit is not shown. Equal prior odds and Gaussian signals only.

### T2-28. Arieli, Babichenko, and Mueller-Frank (2021): universal sequential naive learning pairs

- **Status:** Open | **Chapter:** Ch. 11
- **Source:** I. Arieli, Y. Babichenko, and M. Mueller-Frank, Sequential Naive Learning, arXiv:2101.02897v1, Sec. 6, p. 19 (2024 WP Sec. 4, p. 14).
- **Already done:** Sharp sub-case identified (size-invariant continuous increasing belief formation functions g).
- **Still open:** Characterize all pairs (g, sigma) of belief formation and decision rule that achieve universal asymptotic learning.

### T2-29. Anderson and Holmberg (2023): multi-unit auction uniqueness with affiliated signals

- **Status:** Open | **Chapter:** Ch. 12, 13
- **Source:** E. Anderson and P. Holmberg, EPRG WP 2310 / CWPE 2339, Sec. 2.4, p. 10 (2023; IFN WP 1460, 2024).
- **Already done:** With independent supply, one symmetric regular equilibrium (Lemma 8).
- **Still open:** What restrictions give uniqueness beyond that (asymmetric or irregular strategies, or supply that depends on the signals). Without restrictions it fails already for two bidders and one unit: with uniform signals and value x1 + x2 there are classical asymmetric equilibria b1(x) = x + h(x), b2(y) = y + h^{-1}(y). Related finite-signal results, outside the authors' model: Problem 209 page.

### T2-30. Angeris, Evans, and Chitra (2021): CFMM trading fees and theta-decay replication

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** G. Angeris, A. Evans, and T. Chitra, Replicating Market Makers, Digital Finance 5(2), 367-387 (2023), arXiv:2103.14769v1, pp. 14, 16, 20.
- **Already done:** Three conjectures verified verbatim from arXiv preprint.
- **Still open:** Settle whether positive trading fees can restore self-financing theta-decay replication for arbitrary CFMMs.

### T2-31. Bikhchandani and Riley (1991): asymmetric discontinuous open-auction equilibria

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** S. Bikhchandani and J. G. Riley, Equilibria in Open Auctions, JET 53(1), 101-130 (1991), Sec. 3, p. 107.
- **Already done:** Finite-signal example checked (does not settle the continuous-signal statement).
- **Still open:** With n > 2 bidders and continuous affiliated signals, does an asymmetric discontinuous or non-strictly-increasing equilibrium exist?

### T2-32. Ashkenazi-Golan, Tsodikovich, and Viossat (2023): BAFO two-stage auction uniqueness

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** G. Ashkenazi-Golan, Y. Tsodikovich, and Y. Viossat, Economic Theory 76, 1329-1362 (2023), HAL hal-04099021v1, p. 4.
- **Already done:** Second search clear.
- **Still open:** Whether the revenue-maximizing equilibrium remains unique under fewer bidders when less first-stage information is disclosed.

### T2-33. Amaral (2026): microstructure mean-reversion filtering loss

- **Status:** Partial | **Chapter:** Ch. 12
- **Source:** Amaral, Optimal Trading of Microstructure Mean Reversion, arXiv:2608.00885v1, Sec. 4 (2026).
- **Already done:** Exact correlated-noise Kalman-Bucy filtering loss derived on the Gaussian surrogate and checked numerically.
- **Still open:** Non-Gaussian point-process filter loss and Lean 4 formalization.

### T2-34. Amaral (2026): threshold-band optimality on the pure-jump tick-grid process

- **Status:** Partial / Wall | **Chapter:** Ch. 12
- **Source:** Amaral, Optimal Trading of Microstructure Mean Reversion, arXiv:2608.00885v1, Abstract (2026).
- **Already done:** On the OU surrogate, the symmetric threshold band is optimal; partial pathwise checks done on paper.
- **Still open:** Prove optimality of a spread-state-dependent threshold class on the pure-jump tick process, or construct a strategy beating it.

### T2-35. Burdzy and Pitman (2019): coherent opinions of informed experts (r > 2)

- **Status:** Partial / Wall | **Chapter:** Ch. 11
- **Source:** K. Burdzy and J. Pitman, arXiv:1903.07773, Problems 5.3 and 5.4 (2019).
- **Already done:** Range p in [p*, 1-p*], r >= alpha_0 follows by mixing from Kravchenko Theorem 1.3.
- **Still open:** Case p < p* (blocked at a two-variable state-0 inequality) and Problem 5.4 outside eq. (5.5).

### T2-36. Cai, Li, and Wu (2026): exact 2/3 welfare guarantee with endogenous disclosure

- **Status:** Partial paper proof | **Chapter:** Ch. 13
- **Source:** Y. Cai, Y. Li, and J. Wu, Multi-Dimensional Screening with Endogenous Information Disclosure, arXiv:2502.17809v3 (2026).
- **Already done:** Lower bound improved from 3/5 (0.6000) to 500/833 (about 0.60024) on paper with exact rational verification.
- **Still open:** Close the gap between 500/833 and 2/3, plus second reader check and Lean 4 formalization.

### T2-37. Chen (2026): sequential calibration game off-diagonal bound

- **Status:** Partial / Wall | **Chapter:** Ch. 12
- **Source:** E. Chen, Narrowing the Sequential Calibration Gap from Both Sides, arXiv:2612.20611v1, Sec. 6 (2026).
- **Already done:** Exact table for n <= 12 and gap-buffering witnesses S(11,5)=4 and S(12,8)=5 > S(11,8)=4.
- **Still open:** Determine whether S(n,m) <= (1/2 - eps) n throughout C sqrt(m) <= n <= m.

### T2-38. Cohen (2026): static common posted prices with XOS buyers

- **Status:** Open / Wall | **Chapter:** Ch. 12
- **Source:** I. R. Cohen, Balanced Posted Prices in Stationary Two-Sided Markets, arXiv:2610.31153v1 (2026).
- **Already done:** Exhaustive 12,145-instance search found 0 counterexamples with LP-dual rationing (28+ without rationing); Lean route obstruction documented.
- **Still open:** Prove or refute a capacity-sensitive C_min/(C_min + 1) guarantee for static common posted prices with XOS buyers.

### T2-39. Cvitanic, Prelec, Radas, and Sikic (2026): smooth IC truth serums for n > 2

- **Status:** Partial Lean | **Chapter:** Ch. 12
- **Source:** J. Cvitanic, D. Prelec, S. Radas, and H. Sikic, arXiv:2611.38434v1, Sec. 7, p. 18 (2026).
- **Already done:** **Part solved in v53.73 as [Problem 204 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/cvitanic-gen-n.html):** Lean 4.36 + Mathlib (`Main.lean`, commit `02eaa8195`, 25/25 std axioms) constructs a `C^1` strictly IC smooth truth serum for `m = 2` and ALL `n = N + 1 >= 3` with genuinely `N`-way strict matching bonus.
- **Still open:** Complete iff characterization of C1 IC mechanisms in the m x n case with n > 2.

### T2-40. Halpern, Kehne, and Tucker-Foltz (2022): interval disclosure by two buyers

- **Status:** Solved | **Chapter:** Ch. 12, 13
- **Source:** D. Halpern, G. Kehne, and J. Tucker-Foltz, Can Buyers Reveal for a Better Deal?, IJCAI 2022 (arXiv:2106.13882v2), Conj. 3.2 and 3.3.
- **Already done:** **Conjecture 3.2 solved in v53.82 as [Problem 208](https://sebthedoc.github.io/the-price-of-being-right/solved/disclosure-full-k1.html):** it is false, and over all finite interval partitions the welfare is at most 29/168 (our own bound, the supremum). **Conjecture 3.3 solved as Problem 63 in `OPEN_PROBLEMS_SOLVED.md`:** it is true, no symmetric interval partition, finite or infinite, gives more than the 1/6 of no disclosure (Lean).
- **Still open:** Nothing in the two conjectures. Not in Lean: the equilibrium and auction steps.

### T2-41. Frongillo (2025): infinite-time game-theoretic minimax duality

- **Status:** Partial Lean | **Chapter:** Ch. 10
- **Source:** R. Frongillo, Minimax Duality in Game-Theoretic Probability, arXiv:2512.21026v1, Sec. 1.4 p. 11 and Sec. 6.2 p. 61 (2025).
- **Already done:** Non-full-support lift of Example 4.17 to T = infinity verified in Lean. **Part solved in v53.77 as [Problem 212 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/frongillo-gt-full.html):** Lean 4.36 + Mathlib (`Main.lean`, from `FrongilloFull.lean` commit `ab1c1f32e`, 34/34 std axioms) formalizes the discrete/finite-horizon algebraic core, explicit full-support 2-point atom laws on `[-1, 1]` and `R`, finite kernel pasting (`theorem_B1_full_support_strengthening`), multi-step collapse of unbounded linear gambles on `R`, and Propositions B2, B3, and B4.
- **Still open:** Printed full-support conjecture for countably infinite time and infinite outcome sets Y = [-1,1] or R.

### T2-42. Frongillo (2025): price equality beyond chain of measure sets

- **Status:** Partial Lean | **Chapter:** Ch. 10
- **Source:** R. Frongillo, Minimax Duality in Game-Theoretic Probability, arXiv:2512.21026v1, Remark 3.23, p. 44 (2025).
- **Already done:** Finite Hahn-Banach duality and Fin 3 witness verified in Lean.
- **Still open:** Conditions for sequential price equality E_bar* = E_bar when Delta_0^T = Delta_0 fails.

### T2-43. Ganesh and Hartline (2025): partial-prior reduction frameworks

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** A. Ganesh and J. Hartline, Combinatorial Pen Testing, ITCS 2025, LIPIcs 325, Sec. 7, p. 52:20.
- **Already done:** Lean passes for two bounds on single price rules (no reduction framework yet).
- **Still open:** Identify black-box reduction frameworks preserving consumer-surplus guarantees under single-sample or random-order models.

### T2-44. Huleihel and Shayevitz (2020): exact constant in mismatched cascades

- **Status:** Partial | **Chapter:** Ch. 8
- **Source:** W. Huleihel and O. Shayevitz, AISTATS 2020, PMLR 108:549-558, arXiv:2006.04117v1, Sec. 2, p. 7.
- **Already done:** Limit proved to be 0 on part of the parameter range on paper.
- **Still open:** Characterize lim_{t->inf} t^{E(P,Q)} P_{e,t}(P,Q) for rho = 1, rho near 1, rho outside (rho0, rho1), and E >= 1.

### T2-45. Kremer, Mansour, and Perry (2014): first-best stochastic exploration mechanism

- **Status:** Partial / Wall | **Chapter:** Ch. 11
- **Source:** I. Kremer, Y. Mansour, and M. Perry, Implementing the Wisdom of the Crowd, JPE 122(5), 1007 (2014).
- **Already done:** Exact finite-horizon LP, strong-duality IC-adjusted Bellman characterization, and T=4,5 randomized pooling example.
- **Still open:** General closed-form characterization (hits non-indexability and global IC coupling wall).

### T2-46. Luo and Wolitzky (2026): folk theorems for social learning joint limits

- **Status:** Partial / Wall | **Chapter:** Ch. 11
- **Source:** D. Luo and A. Wolitzky, Folk Theorems for Social Learning, arXiv:2611.25280v2, Sec. 5 (2026).
- **Already done:** Event-(1) concentration removal for injective rho_1 and small extremal correlation-free threshold-k equilibrium verified. **Part solved in v53.76 as [Problem 210 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/luo-wolitzky-full.html):** Lean 4.36.0 + Mathlib (`Main.lean`, 32/32 std axioms) verifies core real-valued Bayesian and IC inequalities for generic `N = 2, |S| = 3`, arbitrary-`N` unanimity cascades, and the `N = 3` non-unanimity deviation-profit inequality (minor `d = 2` vs `d = 3` delay-exponent slip noted).
- **Still open:** Repeated-game PBE wrapper, `V*_N` attainment and joint-limit scaling rates, boundary `r_tilde`, general `|Theta|, |A|, |S|`, and non-unanimity fixed `N >= 3`.

### T2-47. Oki and Sato (2026): potential function for ascending auctions with frictions

- **Status:** Solved (whole, negative answer) | **Chapter:** Ch. 12
- **Source:** T. Oki and R. Sato, arXiv:2604.10563v3 (accepted at EC'26), Problem 6.2, pp. 22-23 (2026).
- **Already done:** **Solved in v53.70 as [Problem 198](https://sebthedoc.github.io/the-price-of-being-right/solved/oki-sato-frictions-potential.html):** even with the convex hull included in condition (i), an explicit two-good, three-buyer market with linear non-separable payment functions yields a 2-row Farkas contradiction ruling out any polyhedral convex potential L and positive direction map d. Finite/rational market properties and cleared-denominator Farkas algebra are verified in pure Lean 4.36; the polyhedrality-to-constant-gradient real-analysis bridge is proved on paper.
- **Still open:** Whether a smooth, non-polyhedral convex potential exists remains open (840-trial simplex sweep found no finite-set contradiction).

### T2-48. Sasaki (2026): self-confirming similarity and tacit collusion

- **Status:** Partial | **Chapter:** Ch. 11, 12
- **Source:** S. Sasaki, Self-Confirming Similarity, arXiv:2612.38196v1, pp. 58-59 (2026).
- **Already done:** Small-noise kappa > 0 PD polarization, global-maximizer collusive monoculture, and two-group threshold proved. **Part solved in v53.74 as [Problem 207 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/sasaki-2026-self-confirming-similarity-collusion.html):** gate-verified Round-2 Lean 4.36.0 + Mathlib (`Main.lean`, from `Main_r2.lean` commit `881ead806`, 39/39 std axioms) verifies zero-noise `U3` and pure-integer `U4` stepping-stone SCSE witnesses (`w_3 = max_g c_g = 2/5 < 25/56`) with continuous `Delta_3`/`Delta_4` strict global-maximiser certificates.
- **Still open:** M >= 3 actions, general non-PD bound, learning foundation, and history-dependent play under small noise.

### T2-49. Tang and Wang (2026): tight ratio of SPA with reserve (known 2nd order statistic)

- **Status:** Partial paper proof | **Chapter:** Ch. 12
- **Source:** Z. G. Tang and S. Wang, Robust Mechanism Design with Anonymous Information, arXiv:2602.20429v3, Sec. 6 (2026).
- **Already done:** Universal interval narrowed to 0.5857 < rho* <= 1/1.646 < 0.6076 on paper (n=2 ratio is 2/3). **Part solved in v53.74 and upgraded in v53.77 as [Problem 206 (answered earlier)](https://sebthedoc.github.io/the-price-of-being-right/solved/tang-wang-tight.html):** Lean 4.36 + Mathlib (`Main.lean`, 9/9 std axioms) certifies `vCert = 3292309/2000000` for all `m >= 2, t >= 0`, yielding conditional bound `rho* <= 2000000/3292309 < 10000/16461`; companion `LowerTW.lean` (20/20 std axioms) adds exact `n = 2, n = 3` closed forms and rational certificates for `n = 4, 5, 10` (analytic global adversary reduction remains open). A manuscript of 25 November 2026 in [EDGE-Public](https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/second-statistic-auction-sharp-ratio) states a smaller bound and the reduction from the mechanisms (their claim, not checked by us; found on 30 December 2026). Problem 206 is not counted as solved.
- **Still open:** Determine the exact tight worst-case ratio rho* and formalize in Lean 4.

### T2-50. Zachariadis and Yang (2026): bundle-recombining double auction ex-ante rate

- **Status:** Partial | **Chapter:** Ch. 12
- **Source:** K. E. Zachariadis and Y. Yang, The Value of Recombining Bundles in Double Auctions, arXiv:2608.06134v4, OA.5.4, p. 65 (2026).
- **Already done:** **Part solved in v53.73 as [Problem 205 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/zy-gap-iii.html):** Lean 4.36 + Mathlib (`Main.lean`, commit `52973fe8e`, 21/21 std axioms) proves the finite LP-relaxation parallelogram swap, pointwise four-gap domination, and discrete `Fintype` Hellinger/TV/Le Cam inequalities (Step 3 constant `C_s` and rough interior densities remain open).
- **Still open:** Net reading across the entire bounded reporting box for multi-good rules.

### T2-51. Brown and McCormick (2026): margin-call mechanic in combinatorial LMSR

- **Status:** Open | **Chapter:** Ch. 4, 12
- **Source:** P. N. Brown and C. McCormick, Carroll Mechanisms, arXiv:2601.01013v1, Sec. 4.5.1, p. 20 (2026).
- **Already done:** Initial status check open; full citing-works list still needs review.
- **Still open:** Does a deterministic margin-call mechanic exist in leveraged combinatorial LMSR markets that prevents both insolvency and capital extraction?

### T2-52. Babaioff, Kleinberg, and Paes Leme (2012): optimal revenue from uncommitted buyers

- **Status:** Part solved (exact Example 5.3 optimum, v53.78) | **Chapter:** Ch. 12
- **Source:** M. Babaioff, R. Kleinberg, and R. Paes Leme, EC 2012, 92-109, Open Problem 5.1, p. 18.
- **Already done:** **Part solved in v53.78 as [Problem 213 (Part)](https://sebthedoc.github.io/the-price-of-being-right/solved/babaioff-uncommitted-npt.html):** exact rational height-6 peeling witness (`47/100 > 7/15`), exact closed-form transcendental limit `R* = -5/2 - (3/2) W_{-1}(-(9/5) e^{-17/9}) ~ 0.4826981285`, and complete convex dual certificate `L_full` / `L_peel` in Lean 4.36 + Mathlib (`Main.lean`, 32/32 std axioms).
- **Still open:** Characterize revenue-maximizing no-positive-transfer protocols for general contexts `(u, mu)`, decide whether target revenue `R` is algorithmically decidable, and rule out arbitrary randomized early-exit / partial-information leaves inside `T_1` on Example 5.3.

### T2-53. Schied and Zhang: uniqueness of the CARA Nash equilibrium in the Schied and Zhang liquidation game

- **Status:** Paper proof, not machine-checked
- **Source:** A. Schied and T. Zhang, arXiv:1312.7360v5, before Corollary 2.3.
- **Already done:** Schied and Zhang (arXiv 1312.7360v5, before Corollary 2.3) wrote: "It is an open question, however, whether there may be more than one Nash equilibrium for CARA utility maximization." We give a proof that there is no other: in their continuous-time model with a finite horizon and open-loop adapted strategies, for any number of agents and any risk aversions alpha_i >= 0 (they may differ), every CARA Nash equilibrium equals the deterministic equilibrium of their Theorem 2.2. W is assumed to be a Brownian motion of the filtration of the strategies. Paper proof written by one AI session and read by a second AI session. Not machine-checked; no human referee. Some non-stochastic steps are checked in Lean 4 as separate statements with the stochastic facts as hypotheses. The Lean file contains no game, equilibrium or Brownian motion. Its version of the bounded-rates step is a one-path analogue. It does not verify the theorem. [Proof and files](proofs/new-results/liquidation-uniqueness/README.md)
- **Priority:** The authors stated the question as open (arXiv v5, 2015). We found no published solution in a search on 27 December 2026; the journal text was not compared and most citing works were not read in full. We claim no priority.
- **Still open:** Not covered: closed-loop equilibria, random drift or other price processes, infinite horizon, lambda = 0, and the analogous question of Luo and Schied for transient price impact. A check by a human referee is open too.

### T2-54. Dynamic item prices for markets with gross-substitutes buyers

- **Status:** Open; a part has a paper proof, not machine-checked
- **Source:** V. Cohen-Addad, A. Eden, M. Feldman and A. Fiat, arXiv:1511.05646; repeated by B. Berger, A. Eden and M. Feldman, arXiv:2002.06863.
- **Already done:** A part: take any number of buyers, where each buyer values a set of goods at a positive constant times its rank in a paving matroid of rank at least two, and suppose that the buyers can be given pairwise disjoint bases at the same time. Then dynamic item prices reach the optimal welfare, whatever the arrival order and however ties are broken. For two buyers this is already covered by a December 2026 preprint of D. Ireland, which needs less; we found no earlier proof for three or more. The general question remains open. Paper proof written by one AI session and read by a second AI session, with computer tests on small cases. Not machine-checked; no human referee. No priority is claimed. [Proof and files](proofs/new-results/gs-paving-pricing/README.md)
- **Still open:** Whether every market with gross-substitutes buyers has optimal dynamic item prices.

### T2-56. Condorcet winning sets of three candidates: at most 13 voters

- **Status:** Part: paper proof, not machine-checked
- **Source:** SIGecom Exchanges 24(1), Conjecture 3.3; the best general bound we know is five (Song, Nguyen and Lin, arXiv:2506.22133).
- **Already done:** A part: with at most 13 voters, and any number of candidates, three candidates always suffice: there is a set of at most three such that no other candidate is ranked above all of them by half or more of the voters. So a counterexample needs at least 14 voters. With at most five voters two candidates suffice, which cannot be raised to six voters, by an example of Geist. Paper proof written by one AI session and read by a second AI session. Not machine-checked; no human referee. The proof combines Scarf's lemma with an elementary count and may be known to specialists. We found no earlier statement for up to 13 voters. No priority is claimed. (For up to five voters the bound of three already follows from Elkind, Lang and Saffidine.) [Proof and files](proofs/new-results/condorcet-winning-sets/README.md)
- **Update:** Whether three candidates always suffice is no longer open: "Elections with Condorcet Dimension 4" (hexagon:2611.00898v1, 23 November 2026, https://hexagonmath.org/abs/2611.00898v1) constructs an election in which they do not (AI-generated manuscript with a claimed Lean formalisation; not checked by us). The best known upper bound is five. A further record states that three suffice with at most eleven candidates (hexagon:2611.01002v1, not checked by us); with our bound, a counterexample needs at least 12 candidates and at least 14 voters. Still open: the smallest number of voters for which three candidates fail, and whether four always suffice (they do up to 29 voters). The same argument gives, for every k >= 1, that with at most 2^(k+1)-3 voters and any number of candidates there is a winning set of at most k candidates (k = 2: five voters; k = 3: thirteen). In particular four candidates suffice with at most 29 voters, so an election in which four do not suffice needs at least 30. Paper proof, not machine-checked, not refereed, checked by a second AI agent; it combines Scarf's lemma with an elementary count and may be known to specialists. We found no earlier statement of it (28 December 2026).

### T2-57. For state spaces that are Borel subsets of a Polish space, stability of every stationary policy is equivalent to the long-run discount condition

- **Status:** Paper proof, not machine-checked
- **Source:** Peng, Stachurski and Yeh, arXiv:2612.38181v1, Appendix B.
- **Already done:** For the linear decision processes of Theorem 4.1(a) of Peng, Stachurski and Yeh (arXiv:2612.38181v1), with the additional assumption that the state space X is a Borel subset of a Polish space, there is a stationary Borel policy sigma with rho(K_sigma) = rho(D). Hence rho(K_sigma) < 1 for every stationary policy sigma if and only if the long-run discount condition rho(D) < 1 holds. This answers, for such state spaces, the question left open in Appendix B of that paper. General separable metric state spaces are not covered. Special cases were known: finite models (Proposition 5.1 of the paper); a uniform version for substochastic kernels (Pliska 1978, as reported by James and Collins); countable state spaces with discount factors at most one (James and Collins, J. Appl. Prob. 43, 2006); and, under stronger compactness assumptions, results from nonlinear Perron-Frobenius theory and risk-sensitive control. The proof has not been refereed or formalised. The same equivalence holds under Theorem 4.1(b) with finite A, G Borel and X a Borel subset of a Polish space, with no Feller condition. Written by AI; one step replaced and checked by further AI sessions; no human referee. Significance is modest. [Proof and files](proofs/new-results/policy-stability-discounting/README.md)
- **Still open:** General separable metric state spaces, and a check by a human referee.

### T2-58. Two Radner equilibria with exponential utilities for the same data

- **Status:** Paper proof, not machine-checked
- **Source:** L. Escauriaza, D. C. Schwarz and H. Xing, Ann. Appl. Probab. 32 (2022), arXiv:2008.03500v3, Remark 3.5: "Uniqueness of equilibrium remains an important open question, which we left for future investigation."
- **Already done:** For two agents with equal risk tolerances and a two-dimensional Brownian state, there exist terminal data satisfying Assumption 3.3 of [ESX] for which at least two Radner equilibria in the sense of Definition 2.1 have distinct stock price processes. The drift of the state is zero and its diffusion matrix is the identity. The dividend is C^3 with Gaussian decay. Both equilibria have bounded Markovian gradients and stock volatility nonzero almost everywhere with respect to time times probability. Thus Assumption 3.3 alone does not ensure uniqueness. Paper proof, found, written and reviewed by AI systems. Not machine-checked; no human referee. No priority is claimed. Not asserted: different initial prices, an exact number of equilibria, a positive lower bound for the volatility, multiplicity for a fixed dividend at arbitrarily short horizons, or priority over every later publication. [Proof and files](proofs/new-results/radner-two-equilibria/README.md)
- **Later work:** B. Rubtsov, "Two equilibrium prices in an incomplete market with exponential utilities", dated 30 December 2026 ([doi:10.5281/zenodo.25792080](https://doi.org/10.5281/zenodo.25792080)), also shows that the equilibrium price need not be unique. The result here was public in this repository from 27 December 2026, 21:42 UTC (commit 0f84740a, tag v53.106); the Zenodo record of the note was created on 30 December 2026, 12:19 UTC. The note does not cite this page, and we list it as later independent work. How the two differ, as far as we read the note (we have not checked its proof): its market has a three-dimensional state with a bounded drift, its dividend and endowments have compact support, its two equilibria already have different prices at time zero, and the signs of three integrals are checked with interval arithmetic. Ours has a two-dimensional state with zero drift and a dividend with Gaussian decay, and does not assert different initial prices.
- **Still open:** A check by a human referee and a Lean formalisation.

### T2-59. Selling separately or as a bundle: a randomised lower bound of 2.2007 for one additive buyer

- **Status:** Part, computer-assisted, not peer reviewed
- **Source:** Y. Giannakopoulos and J. Hahn, arXiv:2609.35711v3.
- **Already done:** For one additive buyer and independent items, there is a product distribution with finitely many items and finitely many values such that REV > 2.2007 · max{SREV, BREV}. The witness is a truthful, individually rational mechanism that sells lotteries (it is randomised). The instance is obtained from a many-items limit and is astronomically large. Compared with the lower bound 2.19 stated by Giannakopoulos and Hahn (arXiv 2609.35711v3), this is a small numerical increase for randomised mechanisms; the upper bound 2.5 and the exact ratio remain open. The authors of that paper report having seen slightly better, unpublished instances, so we claim no priority. Partial result, computer-assisted, not peer reviewed. Written by AI and checked by a second AI agent; not machine-checked in Lean; no human referee. [Proof and files](proofs/new-results/srev-brev-randomised/README.md)
- **Still open:** The exact ratio between the upper bound 2.5 and the known lower bounds.

### T2-61. Two rounds of communication suffice in a new family of bilateral trade instances

- **Status:** Partial result; paper proof, one case also Lean-checked; independently checked by AI agents; not refereed. The conjecture remains open.
- **Source:** J. Mao, R. Paes Leme and K. Wang, arXiv:2106.02150 (ITCS 2022), §3.4.
- **Already done:** Mao, Paes Leme and Wang (arXiv:2106.02150; ITCS 2022) conjectured that with finitely many buyer values and seller costs, finitely many rounds of their communication protocol always reach efficient trade. They proved that two rounds suffice when the buyer has two possible values. We show that two rounds suffice for any finite number of buyer values and seller costs whenever at most one seller cost lies strictly below the third-highest buyer value (for all priors). With two buyer values the condition is empty, so this contains their theorem. With three buyer values it says that at most one cost is below the lowest value. Their example that needs at least three rounds has two costs below the lowest value, so it lies outside the family. Instances with two or more costs below the third-highest value are not covered. We found no published proof of this case (searched 28 December 2026). One case is also machine-checked in Lean, by a different argument: two seller costs l < h and any number of buyer values, where exactly two buyer values exceed h (all priors). Lean also checks that one round is not enough in an example of this case (buyer values 3, 6, 12, seller costs 0 and 4, uniform buyer prior, cost 4 with probability 1/3). The general family above is not machine-checked. [Proof and files](proofs/new-results/efficient-communication/README.md)
- **Still open:** The conjecture, in particular for instances with two or more seller costs below the third-highest buyer value.

### T2-63. Rostek and Yoon, Theorem 2: no symmetric linear equilibrium with three assets and uncontingent schedules

- **Status:** Counterexample; the nonexistence of a solution to the first-order conditions is Lean-checked, the step from equilibrium to those conditions is not formalised. Checked by an independent AI reviewer; not refereed.
- **Source:** M. Rostek and J. H. Yoon, "Exchange Design and Efficiency", Econometrica 89(6), 2021, Theorem 2.
- **Already done:** Rostek and Yoon, "Exchange Design and Efficiency" (Econometrica 89(6), 2021), Theorem 2, states that a symmetric linear Bayesian Nash equilibrium exists. With uncontingent schedules this does not hold as stated for three assets. Take one asset per exchange, payoff covariance [[3,2,1],[2,2,2],[1,2,4]], equal risk aversion, and endowments with private variance σpv > 0 and common variance σcv ≥ 0, independent across assets. For any number of traders from 3 to 8 there is no symmetric linear equilibrium in which demand is strictly downward-sloping in every exchange. The existence argument in the supplement has two gaps: the inequality after (S24) does not follow, because the product there is not a congruence; and the signs of the map at two corner points do not license Brouwer's theorem. This example by itself does not contradict the paper's other conclusions. A separate result, added below, shows that Corollary 2 does not hold as stated. Computer-checked (Lean 4, standard axioms): that the first-order conditions of such an equilibrium have no solution. The step from "equilibrium" to those conditions is the paper's own (Proposition 2) and was re-derived by hand, not formalised. "Strictly downward-sloping" is essential. If an exchange may be closed (zero demand by all), such profiles are equilibria; then existence is trivial and two-asset uniqueness fails wherever trade is also an equilibrium. Note 16 of the paper is ambiguous on this. The example by itself contradicts none of the other conclusions, and Theorem 1's equilibrium conditions agree with an independent derivation. It does not mean every later result was re-proved. Proposition 3, for general K ≥ 3, takes existence in some multi-exchange design as given; it is not refuted here and was not re-audited. [Lean file and review](proofs/new-results/exchange-design/README.md)
- **Added, Corollary 2:** Corollary 2 of the paper does not hold as stated, in either direction between its statements (ii) and (iii): with separate exchanges, equilibrium is said to be ex post exactly when every pair of imperfectly correlated assets shares an exchange. Setting: at least three traders with equal risk aversion and the same linear strategy, strictly downward-sloping demand, endowments independent across assets with equal variances. Sharing an exchange is not enough. Take three assets with unit variances and all correlations equal to the same number between -1/2 and -1/3, and one exchange for each pair. There is no ex post equilibrium and none with symmetric price impacts. Whether there is an equilibrium with non-symmetric price impacts that is not ex post is open. Sharing is not needed. With correlations r, r and r squared (0 < |r| < 1) and exchanges for assets {1,2} and {2,3}, assets 1 and 3 share no exchange, yet there is an ex post equilibrium with the allocation of one joint auction. The corrected condition, for any market structure: an ex post equilibrium exists exactly when the inverse of the covariance matrix is a sum of positive definite blocks, one for each exchange, and it then has the joint auction's allocation. So the market of the paper's Example 4 need not reproduce joint clearing, and two assets per exchange do not suffice for every covariance matrix. Lean checks these statements from the traders' first-order conditions (standard axioms only). Not formalised: that equilibrium is equivalent to those conditions, the price impact formula, the conditional mean, that equal allocation and prices give equal payoffs, and statement (i) of the corollary (argued on paper only). Checked by a second AI reviewer; not refereed. The related matrix class for two-asset blocks is known (factor width at most two, Boman, Chen, Parekh and Toledo, 2005). About 31 citing works were found and 17 of them were not opened; we found no earlier statement of this. [Proofs](proofs/new-results/exchange-design/COROLLARY2.md)
- **Still open:** Whether the three-pair market above has an equilibrium with non-symmetric price impacts. Asymmetric, nonlinear and closed-exchange equilibria are not covered. Proposition 3 of the paper, for general K of at least 3, takes existence as given and was not re-audited.

### T2-64. Stationary linear equilibria exist in the Sannikov-Skrzypacz trading model with unequal traders

- **Status:** New result, not a solved stated open problem. Existence theorem Lean-checked from equations (15) and (16); checked by a second AI agent; not refereed.
- **Source:** Y. Sannikov and A. Skrzypacz, "Dynamic Trading: Price Inertia and Front-Running", version of 7 December 2016.
- **Already done:** In the trading model of Sannikov and Skrzypacz (Dynamic Trading: Price Inertia and Front-Running, version of 7 December 2016), the equations (15) and (16) for a stationary linear equilibrium have a solution with the properties their Proposition 3 asks for, for every number of at least three large traders, all holding costs and every discount rate r > 0. So a stationary linear equilibrium exists. Every trader trades, the price coefficients are negative, and apart from the efficient direction, where holdings are proportional to 1/b_i and nobody trades, holdings revert. The authors say the system cannot in general be solved in closed form and solve examples numerically; we found no general existence result in any public version (the 2023 draft mentioned on the author's page is not posted; SSRN not searched). If the costs take only two values, there is such an equilibrium in which every pair of traders trades (paper proof). The existence theorem (equations (15) and (16), the signs, the kernel and the eigenvalue conditions, including the never-trade matrices) is checked in Lean 4 with standard axioms only. Proposition 3 of the article, the step from these equations to an equilibrium, is cited, not formalised. The two-cost all-pairs statement is on paper only. Checked by a second AI agent; not refereed. Page 14 of the article calls Q stable if it has no eigenvalues with positive real parts; by its law of motion (12), dX = Sigma dZ - QX dt - Q^i y dt, the condition needed is the opposite sign, which our solution satisfies (zero eigenvalue along 1/b, all others positive real part). [Proof and files](proofs/new-results/sannikov-skrzypacz-existence/README.md)
- **Still open:** Uniqueness; whether all pairs trade with three or more different costs; two traders; a competitive fringe.

### T2-65. Search markets with a common pool of buyers have one steady state, and every starting point leads to it

- **Status:** New result, not a solved stated open problem. Lean-checked for the matching rate lambda x y; checked by a second AI agent; not refereed.
- **Source:** D. Duffie, N. Garleanu and L. H. Pedersen (one asset); A.-S. Belanger, G. Giroux and M. Moisan-Poisson, arXiv:1308.2957; A.-S. Belanger and N. Ndoune, arXiv:1411.7991; arXiv:1806.01924, Theorem 3.1 and Lemma C.1.
- **Already done:** In the search market with several assets and one common pool of buyers (Duffie, Garleanu and Pedersen for one asset; Belanger and coauthors for several), there is exactly one steady state and every starting point leads to it, for all parameters. Lean checks this for the standard matching rate lambda x y, taking existence of solutions as given by standard theory. More general matching rates, including dealers, are proved on paper only. Local stability for several assets was stated in arXiv:1806.01924 (Theorem 3.1); the statement is true, but its printed proof rests on Lemma C.1, which is false (a three-asset counterexample is given). The result here is global. No earlier global proof found (arXiv, HAL, hexagonmath and a further search, 28 December 2026; a limited search). Checked by a second AI agent; not refereed. [Proof and files](proofs/new-results/search-market-global-convergence/README.md)
- **Still open:** A machine-checked proof for general matching rates; existence of solutions from each starting point is not formalised.

### T2-66. A first-price auction with bidders who have no regret at every own value earns a share of the second highest value

- **Status:** New result, not a solved stated open problem. Lean-checked; checked by a second AI agent; not refereed.
- **Source:** Related work: L. Zhang, arXiv:2610.24901, Theorem 4; M. S. Ahunbay and M. Bichler, arXiv:2401.01185.
- **Already done:** In a first-price auction with N bidders whose values are independent draws from one law, suppose that no bidder, at any own value, would have gained by a fixed other bid, and that what the others bid does not depend on the bidder's own value. Then expected revenue is at least (sqrt N - 1)/(sqrt N + 1) times the expected second highest value, for every law with finite mean. The share is 0.17 for two bidders and tends to 1. This answers no question printed by others. The others' bids must be independent of the own value (common signals are covered). The expected highest bid is assumed finite. The constant is probably not sharp. Zhang (arXiv:2610.24901, Theorem 4) already bounds revenue from below for symmetric private values over a larger set of equilibria; that bound is better for concentrated laws but is not a share of the second value. For strictly concave value laws, Ahunbay and Bichler (arXiv:2401.01185) show that the symmetric coarse equilibrium is the ordinary one, which gives much more there. With an average regret of eps the bound loses N (sqrt N - 1) eps. Checked in Lean. Lean checks the bound, its version with average regret and a non-vacuity example. Checked by a second AI agent; not refereed. No earlier statement of this bound found (arXiv, Zenodo, hexagonmath, web search, 28 December 2026). [Proof and files](proofs/new-results/first-price-revenue-share/README.md)
- **Still open:** Whether the constant is sharp (probably not).

### T2-67. Uniqueness of recursive utility when the state is unbounded

- **Status:** Research result, not a solved stated open problem. Lean-checked in the parts said; checked by a second AI agent; not refereed.
- **Source:** J. Stachurski, O. Wilms and J. Zhang, arXiv:2212.00275 (compact state spaces); T. M. Christensen, arXiv:2008.00963.
- **Already done:** Long-run risk models define lifetime utility by a recursion. On compact state spaces and under standard regularity conditions, it has at most one solution (Stachurski, Wilms and Zhang). Christensen noted that no such result existed for unbounded states and the preferences these models use. We give a sufficient condition for uniqueness (theta < 0), checked in Lean. In the Gaussian model with one state variable and constant volatility there is exactly one solution if a number Lambda is below one and none otherwise (also in Lean). In a model where the variance follows an autoregressive gamma process, a proof on paper gives the same while risk is moderate; when risk is large a solution always exists, but we have not proved uniqueness there, and the boundary case is not covered. Unboundedness matters: in an economy (constructed, not calibrated) where consumption stays flat in a slump and on recovery is multiplied by G^n, n the length of the slump and G = 0.9^(-1/9), consumption growth is stationary and the recursion has a continuum of solutions (Lean). Checked by a second AI agent; not refereed. Searched on 28 December 2026 (Zenodo, hexagonmath, arXiv): we have not seen this elsewhere. The paper proofs mentioned above are not published with this card. [Lean file and notes](proofs/new-results/epstein-zin-uniqueness/README.md)
- **Still open:** This does not show that calibrated values are correct or that numerical methods converge. Solutions that depend on past history are not covered (whenever a solution exists there are many, proof on paper). No formally posed open problem is settled.

### T2-68. Very cautious traders and bond purchases: does each purchase stay in its own part of the market?

**Source:** Dimitri Vayanos and Jean-Luc Vila, A preferred-habitat model of the term structure of interest rates, Econometrica 89(1), 2021, page 100: "We expect full localization when there is a large number of demand factors and arbitrageurs are highly risk-averse." And: "Extending the full localization result for the effects of demand shocks requires extending our solutions to a large number of demand factors and is left for future work."

*The question.* When a central bank buys bonds of one maturity, say ten years, do interest rates move mainly near ten years, or everywhere? In this model the answer depends on traders who link the maturities. The authors expected that when these traders become very unwilling to take risk, and demand comes from many separate sources, each purchase mainly moves its own part of the market.

*What is shown, in part.* Take the limit of very high risk aversion. With a fixed number of demand sources, and a demand slope that does not increase with maturity, a change in demand of one sign at one maturity still moves yields at almost every other maturity. This is shown for the solutions constructed in the proof, not for all solutions of the model. Now let the number of sources grow afterwards, in one special family with exponential demand slope, exponential source shapes and no longest maturity. A regular demand change that leaves the very shortest maturity alone then ends up moving only the maturities it hits, in an average (mean-square) sense: here the expectation is right. Some other demand changes do not do so, and for a purchase at a single maturity the largest effect need not stay at that maturity.

*A related ordering.* Walker Ray, Michael Droste and Yuriy Gorodnichenko, Unbundling quantitative easing, Journal of Political Economy 132(9), 2024, page 3150, state "a version of the localization hypothesis" as display (29): at high risk aversion, short demand shocks have relatively larger effects on short maturities and long ones on long maturities, maturity by maturity. With two demand factors of the shapes in their equations (30) and (31), with their parameter values 0.5, 0.2 and 0.1, there are solutions for all large risk aversion where the effect of the long factor relative to the short one is smaller at 20 years than at 10. So the display does not always hold. It is stated as a hypothesis, not as a theorem. Their appendix uses an averaged version of the ordering, which this example does not test. The model has several solutions, and that this one is reached by raising risk aversion continuously from zero is seen only numerically. Their empirical results and their calibration at finite risk aversion are not affected.

*What it does not say.* No published theorem is contradicted and no data are tested. Nothing is shown about all solutions of the model, other factor shapes, a longest maturity, or the other order of the two limits. The case of one demand source was already treated by Vayanos and Vila (their Lemma A.2).

*Proof and Lean.* The proofs are on paper, in [PROOF.md](proofs/open-problems-partial/vayanos-vila-2021-localization/PROOF.md). The failure of display (29) also uses a computation with guaranteed error bounds, [habitat_check.py](proofs/open-problems-partial/vayanos-vila-2021-localization/habitat_check.py). Lean checks only the core of the growing-number statement, as facts about a space of square-integrable functions: the formula for the response, the bound and the limit for regular changes, and the existence of a change whose responses grow without bound. It checks nothing about the model at finite risk aversion, the fixed-number statement or the ordering. The file is [HAB.lean](proofs/open-problems-partial/vayanos-vila-2021-localization/HAB.lean). The work was done and checked by AI agents and a proof assistant. No human expert has reviewed it. If you know an earlier answer or find an error, please tell us with the exact reference.

## Tier 3: Specific open problems from literature (checked pool)

All verified public open, partial, or wall-documented candidates retained in our checked pool. Candidates marked dropped, duplicate, already answered, unconfirmed wording, or outside the monograph's scope are omitted.

### T3-01. Primitive conditions for log-convexity of the risk-neutral measure

- **Status:** Open | **Chapter:** Ch. 4, 7
- **Source:** Albagli, Hellwig, and Tsyvinski (2024), JF 79(4), 2715-2758, doi:10.1111/jofi.13361 (HAL hal-04867329v1, pp. 30-31).
- **Question:** Find primitive conditions ensuring log-convexity of the risk-neutral measure m(theta) under noisy information aggregation beyond the canonical 'fundamental plus noise' sufficient statistic.
- **Solution criterion:** Primitive density/signal conditions with a proof (or counterexample showing sharpness of condition (17) and additivity).

### T3-02. Inf-convolution of finitely many countably additive priors per agent

- **Status:** Open | **Chapter:** Ch. 13
- **Source:** Assa (2026), Choquet quantiles, arXiv:2612.33680v1, Sec. 7(2).
- **Question:** Is there a measurable space and finite sets P_1, ..., P_n of countably additive (or atomless) probabilities whose VaR inf-convolution is finite-valued yet a worst-case VaR at no level?
- **Solution criterion:** Explicit counterexample space and priors, or proof that every finite-valued inf-convolution is a worst-case VaR.

### T3-03. Convex-minimal ex-ante bounded-sample peer-prediction estimators

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** Aznag, Bowers, Cummings, Hartline, vonAllmen, and Waggoner (2026), arXiv:2608.16838v1, Sec. 5.
- **Question:** Does the unique convex-minimal unbiased mutual-information estimator extend from fixed-sample estimators to sequential / ex-ante bounded-sample estimators?
- **Solution criterion:** Proof of existence and characterization, or proof that no uniformly minimum-variance stopping estimator exists.

### T3-04. Generalized random-offerer guarantee on ordinary bipartite matching

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** Bei, Wu, and Zhou (2026), arXiv:2609.37997v1, Concluding remarks.
- **Question:** What is the exact worst-case gains-from-trade guarantee of GRO for ordinary bipartite matching without global knapsack constraints?
- **Solution criterion:** Tight constant strictly above 1/e (or a matching ordinary-matching lower bound reaching 1/e).

### T3-05. Aggregation strategies beyond linear extremization

- **Status:** Partial Lean | **Chapter:** Ch. 11
- **Source:** Neyman and Roughgarden (2022), EC 2022, arXiv:2111.03153, Sec. 4.4.
- **Question:** Do more exotic aggregation strategies universally outperform linear extremization for substitutable signals? (Lean already proves a tighter k=3 linear cap < 0.726 and refutes one spread-dependent candidate.)
- **Solution criterion:** An aggregation rule strictly beating optimal linear extremization on all information structures, or a proof of optimality.

### T3-06. Learning with player-specific strategies in first-price auctions

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** Bichler, Hierhager, and Hohener (2026), arXiv:2611.28897v2.
- **Question:** Whether learning dynamics converge when bidders maintain player-specific asymmetric strategies in first-price auctions (starting with n=2, beta_1 != beta_2).
- **Solution criterion:** Convergence theorem or cycling counterexample for asymmetric initial strategies.

### T3-07. When lotteries strictly help with 3 or more products

- **Status:** Partial Lean | **Chapter:** Ch. 12
- **Source:** Cai, Li, and Wu (2026), arXiv:2502.17809v3, Sec. 6, p. 23.
- **Question:** Which value distributions make randomized allocations strictly valuable under endogenous information disclosure with 3+ products? (Binary-type m >= 1 case is Lean-verified.)
- **Solution criterion:** Necessary and sufficient condition for |V| >= 3 and m >= 3 products.

### T3-08. Adversarial bilateral trade profit maximization with one-bit feedback

- **Status:** Open / Wall | **Chapter:** Ch. 12
- **Source:** Castiglioni, Lunghi, and Marchesi (2026), arXiv:2611.09558v1, Sec. 10, p. 42.
- **Question:** Does one-bit trade feedback allow O_tilde(T^{2/3}) regret in adversarial bilateral trade profit maximization, or is larger regret unavoidable?
- **Solution criterion:** Algorithm achieving O_tilde(T^{2/3}) regret, or an Omega(T^{gamma}) lower bound with gamma > 2/3.

### T3-09. Dynamic pricing with size-2 menus against adversarial values

- **Status:** Open / Wall | **Chapter:** Ch. 12
- **Source:** Dai, Lin, and Slivkins (2026), arXiv:2611.10345v1, Sec. 5, p. 23.
- **Question:** Can size-2 menus attain O_tilde(sqrt(T)) regret against adversarial values (the paper solves i.i.d. values)?
- **Solution criterion:** Algorithm attaining O_tilde(sqrt(T)) adversarial regret, or lower bound strictly exceeding sqrt(T).

### T3-10. Anomaly discovery and arbitrage trading: Proposition 2 equilibrium system

- **Status:** Partial paper proof | **Chapter:** Ch. 4, 7
- **Source:** Dong, Liu, Lu, Sun, and Yan (2023/2024), JFQA 59(3), 933-955, Online Appendix fn. 5, p. 5.
- **Question:** Establish existence and uniqueness for the nonlinear equilibrium system in Proposition 2. (Two-period existence proved on paper for strictly interior domain; uniqueness open.)
- **Solution criterion:** Uniqueness proof or counterexample for the nonlinear system, plus Lean 4 formalization.

### T3-11. Equity-efficiency trade-offs in multi-unit equitable auctions

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** Finster, Loiseau, Mauras, Molina, and Pradelski (2026), arXiv:2403.07799v4, Conclusion and Sec. D.3.
- **Question:** Characterize equity-efficiency trade-offs in multi-unit uniform-price vs pay-as-bid auctions where equilibrium allocations can be inefficient (smallest case n=2, d=2).
- **Solution criterion:** Exact efficiency/equity comparison or tight bound across multi-unit demand.

### T3-12. Characterizing elicitation complexity classes C_k

- **Status:** Partial Lean | **Chapter:** Ch. 12
- **Source:** Frongillo, Kash, and Becker (2016), COLT 2016, PMLR 49, Question 3, p. 3.
- **Question:** Characterize the classes C_k = {Gamma : elic(Gamma) = k}. (Strict all-k hierarchy for C_k^{lin} is Lean-verified.)
- **Solution criterion:** Iff characterization over all identifiable properties, not only linear elicitation.

### T3-13. Geometric characterization of elicitable vector-valued properties

- **Status:** Partial Lean | **Chapter:** Ch. 12
- **Source:** Frongillo, Kash, and Becker (2016), COLT 2016, PMLR 49, Question 1, p. 3.
- **Question:** Which vector-valued properties Gamma : P -> R^k are elicitable? (Concrete k=2, n=4 Hessian-PSD obstruction is Lean-verified.)
- **Solution criterion:** Full geometric iff level-set characterization for arbitrary dimension k.

### T3-14. Characterizing all loss functions eliciting a given property

- **Status:** Partial Lean | **Chapter:** Ch. 12
- **Source:** Frongillo, Kash, and Becker (2016), COLT 2016, PMLR 49, Question 2, p. 3.
- **Question:** Given an elicitable property Gamma : P -> R, characterize all loss functions L(r, y) eliciting Gamma. (Binary special case verified in Lean.)
- **Solution criterion:** Complete characterization for general outcome spaces and properties.

### T3-15. Exact approximation ratio of max{SREV, BREV} in multi-item auctions

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** Giannakopoulos and Hahn (2026), arXiv:2609.35711v3, Concluding remarks.
- **Question:** Pin down the exact approximation ratio of max{SREV, BREV} for general independent items, currently bounded in [2.19, 2.5] (and [1.1877, 2.15] for i.i.d.).
- **Solution criterion:** Tight constant matching upper and lower bounds.

### T3-16. Superlinear trading costs without a power bound (Orlicz spaces)

- **Status:** Open | **Chapter:** Ch. 7
- **Source:** Guasoni and Rasonyi (2015), Ann. Appl. Probab. 25(4), 2066-2095, arXiv:1506.05895, Remark 2.4, p. 7.
- **Question:** Can the power-law lower bound G_t(x) >= H_t |x|^alpha (alpha > 1) be weakened to a uniform superlinearity condition lim_{|x|->inf} g(omega, x)/|x| = inf using Orlicz spaces?
- **Solution criterion:** Proof of the superhedging/no-arbitrage estimates under uniform Orlicz superlinearity, or counterexample.

### T3-17. Uniqueness and computation in discriminatory multi-unit auctions

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** Hortacsu and Kastl (2012), JPE 120(5), 833-881, fn. 27 (see also Hortacsu and McAdams 2010, JPE 118(6)).
- **Question:** Whether equilibrium is unique in discriminatory multi-unit auctions under symmetric IPV, and how to compute equilibria in asymmetric discriminatory auctions.
- **Solution criterion:** Uniqueness proof or multiplicity counterexample, and/or provably convergent computation method.

### T3-18. Anonymous pricing revenue guarantee for mixed bidders

- **Status:** Partial Lean | **Chapter:** Ch. 12
- **Source:** Jiang and Skoulakis (2026), arXiv:2606.30162v1, Sec. 8.
- **Question:** Close the gap between 1/e and 1/C* for anonymous posted pricing facing mixed value- and utility-maximizing bidders. (Pure-value/regular case closed in Lean; OPT <= Myerson(G) route refuted for hybrids.)
- **Solution criterion:** Exact sup OPT/REV_AP with hybrid bidders in [C*, e].

### T3-19. Is the tight OPT/AR ratio attained only as n -> infinity?

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** Jin, Lu, Tang, and Xiao (2020), SICOMP 49(5), 927-958, arXiv:1804.00480v2.
- **Question:** Is the tight OPT/AR ratio (currently in [2.15, C* approx 2.6202]) over regular distributions attained at finite n or only in the limit n -> infinity?
- **Solution criterion:** Proof of strict monotonicity/limiting attainment, or explicit finite-n extremal instance.

### T3-20. Tightness of (1 + a^2) local-optimum bound in a-submodular exchange economies

- **Status:** Solved | **Chapter:** Ch. 12
- **Source:** Lehmann (2020), arXiv:1807.00304v4, Sec. 14 (related remark in Sec. 11).
- **Question:** For a > 1, does there exist a finite a-submodular exchange economy with a local optimum f and fractional allocation x attaining val(x) = (1 + a^2) val(f)?
- **Solution criterion:** Exact extremal family attaining 1 + a^2, or strictly sharper upper bound.
- **Already done:** Solved as Problem 245 in `OPEN_PROBLEMS_SOLVED.md`: 1 + a² is best possible, and for a > 1 no finite economy attains it (Lean).

### T3-21. Common-price bilateral trade for k >= 3 units

- **Status:** Partial Lean | **Chapter:** Ch. 12
- **Source:** Lin et al. (2026), arXiv:2609.35888v2, Sec. 15, p. 33.
- **Question:** Exact common-price welfare constants and extremal structures for k >= 3 units. (Lean verifies a 2x2 rational k=3 instance strictly below 0.7275 < 0.7290804.)
- **Solution criterion:** Exact constant r_3* (and general k >= 3) with matching upper and lower bounds.

### T3-22. Liu and Longstaff (2004): collateralized arbitrage beyond log utility

- **Status:** Open / Wall | **Chapter:** Ch. 4, 7
- **Source:** J. Liu and F. A. Longstaff, RFS 17(3), 611-641 (2004), p. 636, doi:10.1093/rfs/hhg029.
- **Question:** Do underinvestment in collateralized arbitrage and possible interim losses before convergence hold for virtually all risk-averse preferences beyond log utility?
- **Solution criterion:** Proof for a specified continuous-time or multi-period collateralized model with general risk aversion, or counterexample (note: 1-period CRRA fails underinvestment).

### T3-23. Finite message complexity in bilateral trade with finite types

- **Status:** Open / Wall | **Chapter:** Ch. 12
- **Source:** Mao, Paes Leme, and Wang (2022), arXiv:2106.02150v1, Sec. 3.4, p. 12.
- **Question:** For finite buyer and seller type spaces, is the bilateral-trade message complexity C(D_B, D_S) always finite?
- **Solution criterion:** General finiteness proof, or explicit finite-type prior pair (D_B, D_S) with C(D_B, D_S) = infinity.

### T3-24. Mayerhofer (2024): non-asymptotic spread threshold eps_0 for control-limit optimality

- **Status:** Open / Wall | **Chapter:** Ch. 7
- **Source:** E. Mayerhofer, Almost Perfect Shadow Prices, arXiv:2401.00970v2, pp. 13-14, problem 3 (2024).
- **Question:** Determine an explicit minimum bid-ask spread eps_0 for which control-limit optimal strategies and asymptotic expansions hold (or show optimality for all eps in (0,1)).
- **Solution criterion:** Explicit eps_0 covering realistic spreads, all-eps proof, or breakdown counterexample for large eps.

### T3-25. Exact minimax sequential calibration exponent gamma*

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** G. Noarov, Optimal Sequential Calibration, arXiv:2612.31356v1, Sec. 1.5 (2026).
- **Question:** Determine the exact numerical value of the minimax sequential binary calibration exponent gamma* within (0.58008, 200/329].
- **Solution criterion:** Exact value or strictly sharper proven upper/lower bounds via the weighted record game.

### T3-26. Targeted-loss exposure frontier without rank locality

- **Status:** Open | **Chapter:** Ch. 12
- **Source:** Odahara (2026), arXiv:2607.29518v1.
- **Question:** Characterize the targeted-loss exposure frontier beyond rank-local classes (smallest open case: n=3 symmetric U[0,1] bidders).
- **Solution criterion:** Exact frontier bound or explicit violation instance for n >= 3.

### T3-27. Ostrovsky (2012): non-separable security, generic prior (remaining questions)

- **Status:** Open | **Chapter:** Ch. 4
- **Source:** M. Ostrovsky, Econometrica 80(6), 2615 (2012).
- **Question:** For a small generic perturbation of Example 1 with a non-separable security, characterize aggregating and non-aggregating equilibria in the strategic trading game (note: mixed-MSR sub-question is solved as #193).
- **Solution criterion:** Existence or non-existence proof in the strategic trading game (not only MSR).

### T3-28. Uniqueness of equilibrium in the multiperiod Gaussian Kyle model

- **Status:** Open / Wall | **Chapter:** Ch. 7
- **Source:** A. S. Kyle, Continuous auctions and insider trading, Econometrica 53 (1985), 1315-1335 (the model).
- **Mentioned by:** The question is mentioned by S. Takayama, Price manipulation, dynamic informed trading, and the uniqueness of equilibrium in sequential trading, JEDC 125 (2021), article 104086 (working paper UQ DP 621, p. 7), whose own subject is the Glosten-Milgrom model. The multiperiod formulation here is ours.
- **Question:** In the finite-horizon single-insider Gaussian Kyle (1985) model, settle equilibrium uniqueness over the unrestricted admissible strategy class beyond linear/analytic restrictions.
- **Solution criterion:** Unrestricted uniqueness proof or a non-linear equilibrium counterexample.

### T3-29. Vodret et al. (2021): uniqueness of linear stationary Kyle equilibrium

- **Status:** Open | **Chapter:** Ch. 7
- **Source:** M. Vodret, I. Mastromatteo, B. Toth, and M. Benzaquen, J. Stat. Mech. 2021, 033410, arXiv:2011.10242v3, Sec. 3.1, p. 5.
- **Question:** Prove or refute uniqueness of the linear stationary equilibrium (fixed point of causal-kernel map eq. (18)) for mean-reverting dividends and general autocovariances.
- **Solution criterion:** Uniqueness proof under explicit kernel/autocovariance hypotheses, or a second linear stationary equilibrium.

### T3-30. Brier-score collective miscalibration for n >= 2 symmetric agents (Conj. 9)

- **Status:** Open (statement mismatch) | **Chapter:** Ch. 12
- **Source:** Z. Wang, When Individually Calibrated Models Become Collectively Miscalibrated, arXiv:2605.18858v1, App. A.1, Conj. 9, p. 14 (2026).
- **Question:** Determine the exact closed-form Brier-optimal deviation for n >= 2 correlated symmetric agents. Note: Theorem 8 Eq. (3) and Conjecture 9 Eq. (8) disagree by a factor of 2 at n=2 (e.g. rho=1, E[b_i]=1/4 gives 1/8 vs 1/16).
- **Solution criterion:** Reconcile the factor-of-2 discrepancy in the source model, then prove the corrected formula for all n >= 2.

## Tier 4: Empirical testing, journal-version checks, and formalization tasks

Empirical tests, measurements, source checks, journal-version comparisons, and verification tasks. For submission mechanics and compute sharing, see [Take part](CONTRIBUTING.md).

| ID | Task | Type | Link | Details |
|---|---|---|---|---|
| T4-01 | Run or refute the 9 prepared prediction suites and 41 frozen forecasts | Empirical test | [Call for Empirical Tests](https://sebthedoc.github.io/the-price-of-being-right/test-it.html) | Test open suites such as lost-analysts, bubbles, gap-map Part 2, and open frozen forecasts (PREDICTION_ALONE.md, PREDICTION_ONE_CHANGE.md, PREDICTION_DEAL.md, PREDICTION_BEGINNERS.md, PREDICTION_WHO.md, PREDICTION_DEBT.md, FORECAST_HALF_YEARLY.md, FORECAST_AFTER.md, FORECAST_LOOKING.md, FORECAST_HOUSE.md, DRAFT_FORECAST.md). Refutations are published openly. |
| T4-02 | Count the money that stood ready against one named gap (former Task 4) | Measurement | [Chapter 7, Sec. 7.5](https://sebthedoc.github.io/the-price-of-being-right/chapters/how-large.html) | Pick one known gap between two prices and tabulate whose money stood ready to bet against it before it opened, at what date, and from which public source (see also Chapter 4, Sec. 4.2.7). |
| T4-03 | Estimate the hazard rate that an error ends by its age (former Task 5) | Empirical test | [Chapter 8, Sec. 8.5](https://sebthedoc.github.io/the-price-of-being-right/chapters/how-long.html) | Choose a class with many cases and open data (warrants, tokens, small new shares), pre-specify error and end definitions, publish code and data URL, and account for right-censored open cases. |
| T4-04 | Natural experiment: did more arbitrage capital shorten a real gap? (former Task 6) | Empirical test | [Chapter 8, Sec. 8.2.5 and 8.3.5](https://sebthedoc.github.io/the-price-of-being-right/chapters/how-long.html) | Identify a real gap with an exogenous shift in arbitrage capital measured apart from the gap itself, and compare closing speeds before and after with uncertainty and confounders. |
| T4-05 | Plan a measurement of money-weighted mistake correlation (former Task 7) | Measurement | [Chapter 5, Sec. 5.3.4 and 5.11](https://sebthedoc.github.io/the-price-of-being-right/chapters/going-wrong.html) | Identify an investor-holdings register linked with expectations across a boom, define the estimator, and validate nominal coverage (e.g., 95%) on synthetic data where ground truth is known. |
| T4-06 | Count how often prices are off by a factor of two (former Task 8) | Measurement | [Chapter 7, Sec. 7.5](https://sebthedoc.github.io/the-price-of-being-right/chapters/how-large.html) | Pre-specify a class of claims whose terminal value is later observed, count how often price misses value by 2x or more with uncertainty, and separate surprise from error (Chapter 3, Sec. 3.3). |
| T4-07 | Find uninformed order sizes per contract in a betting market (former Task 9) | Measurement | [Chapter 3, Sec. 3.8](https://sebthedoc.github.io/the-price-of-being-right/chapters/seeing-wrong.html) | Locate a published source or open dataset giving uninformed order volume per contract (without using bet outcomes) to test the earnings bound in Chapter 4, Sec. 4.3.8. |
| T4-08 | Read abstract-only sources in Chapter 5 in full (former Task 1) | Source check | [Chapter 5](https://sebthedoc.github.io/the-price-of-being-right/chapters/going-wrong.html) | Take ten works cited from abstracts in monograph/going-wrong/sources.bib, read them in full, and return exact page numbers and revised wording where our sentence is wrong or too strong. |
| T4-09 | Check published work against Chapter 2 Table 2.7 gaps (former Task 2) | Literature check | [Chapter 2, Sec. 2.7](https://sebthedoc.github.io/the-price-of-being-right/chapters/right-price.html) | Find papers that explain items listed as unexplained by risk-pricing or behavioral accounts in Table 2.7; report assumptions, what is answered, and what remains open. |
| T4-10 | Search for an earlier source of dispersed-belief error vanishing (former Task 3) | Prior-art check | [Chapter 4, Sec. 4.3.3](https://sebthedoc.github.io/the-price-of-being-right/chapters/what-keeps-right.html) | Check whether price-taking traders losing a shared mistake as order noise vanishes (and its rate) already appears in print, starting from Lambert-Ostrovsky-Panov (2018) and Lou et al. (2019). |
| T4-11 | Verify paywalled journal versions for held items and disagreements | Journal check | [Disagreements](https://sebthedoc.github.io/the-price-of-being-right/disagreements.html) | Compare preprint vs. final published PDFs for items on hold or in Disagreements: Zhang and Vasconcelos (IEEE CDC 2024), Bayraktar and Yu (Math. Finance 2018), Carre-Collin-Dufresne-Gabriel (JET 2022), Bernhardt and Miao (JF 2004), Jarrow and Larsson (2018, 2020), Barlevy and Veronesi (JET 2003), and Barzykin-Bergault-Gueant (Math. Finance 2023). |
| T4-12 | Settle open or re-read items in the verification ledger (former Task 12) | Verification | [How it is checked](https://sebthedoc.github.io/the-price-of-being-right/checked.html) | Pick an open item in verification/ledger/TABLE.md (excluding working: entries), verify it, and record the verdict (including failures) using ledger.py add and ledger.py validate. |
| T4-13 | Close Lean 4 / Mathlib gaps for paper-only proofs | Formalization | [Take part](https://sebthedoc.github.io/the-price-of-being-right/take-part.html) | Formalize any paper-only proof listed in Tier 2 (especially T2-01 through T2-10), or document new Mathlib primitives needed (stochastic integrals, PDMP control, parabolic Sobolev/ABP, and kernel-scale certificate checking without native_decide). |

## How to pick up a problem (for humans and AI agents)

1. **Verify it is still open first.** Check the latest version of the cited paper, citing works, and [Open problems solved](https://sebthedoc.github.io/the-price-of-being-right/solved-problems.html) so effort is not duplicated.
2. **Solve in full or clearly mark a part.** State exact assumptions, quantifiers, and domain. A partial proof or counterexample is welcome if labeled clearly as a part.
3. **Formalize in Lean 4 when feasible.** Use zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and include a concrete nonvacuous witness example.
4. **Disclose gaps and prior exposure.** Report what remains on paper, any unread paywalled versions, any failed attempts, and which AI models or humans performed and checked the work.
5. **Submit openly.** Post in [GitHub Discussions](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/ideas) before starting if you want to coordinate, submit via [issue](https://github.com/sebthedoc/the-price-of-being-right/issues) or [pull request](https://github.com/sebthedoc/the-price-of-being-right/pulls), or email `sebastian.sonntag@tuni.fi`. Accepted contributions are credited by name if you wish (text CC BY 4.0, code Apache 2.0).

---

Sebastian Sonntag, Tampere University. Edition v53.67, 26 December 2026. No independent human referee has examined the results.
