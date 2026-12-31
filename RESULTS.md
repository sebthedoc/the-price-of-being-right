# Results

## Flagship results

One main result and five further flagship results. Of these six, 3 answer their question in full and 3 in part. One is checked in Lean in part, four of the other five (Chares’s conjecture on the p-norm cone; Puccetti and Wang, where the Wang-Wang theorem is assumed; the Shapley network design lower bound; and the list edge-colouring family) have Lean proofs, and the last (Liu, Wei and Xu) is checked in Lean in part, with three facts from the literature assumed. The checks were made by AI; no human referee has examined these results.

### Main result

The Nash risk-sharing equilibrium is unique with three agents, but with four or more agents and at least three states it need not be.

Answered in full. Lean in part. Question: Anthropelos and Kardaras, *Finance and Stochastics*, 2017. The article left uniqueness for three or more agents open. Lean checks the three-agent uniqueness and a four-agent example with three equilibria; that the equations describe equilibrium is a theorem of the article, cited and not formalised. Some cases with equal risk tolerances are still open.

[Page](docs/solved/ak-4agent-disproof.html), [GitHub](https://github.com/sebthedoc/risk-sharing-nonuniqueness), [Zenodo](https://doi.org/10.5281/zenodo.25693270)

### Flagship 1 of 5

In undirected Shapley network design games, the worst-case price of stability is at least 2.396.

Answered in part. Lean proof of the lower bound. Question: Anshelevich and coauthors, 2004 and 2008. Raises the known lower bound from 2.245 (peer reviewed) and 2.334 (TruthMines by tomato414941, unrefereed, Lean). The Lean file is adapted from TruthMines; new are the five-chord gadget, its certificate and the bound. The exact worst case remains open.

[Page](docs/solved/anshelevich-shapley-pos.html), [GitHub](https://github.com/sebthedoc/anshelevich-shapley-pos), [Zenodo](https://doi.org/10.5281/zenodo.25800885)

### Flagship 2 of 5

The List Edge-Coloring Conjecture holds for an infinite family of regular graphs, one for every odd prime.

Answered in part. Lean proof of the family result. Question: Vizing, 1976; Bollobás and Harris, 1985. The cases p = 3 and p = 5 were already covered by Schauz's computation (2017). The general conjecture remains open.

[Page](docs/solved/list-edge-coloring-conjecture.html), [GitHub](https://github.com/sebthedoc/list-edge-coloring-gp), [Zenodo](https://doi.org/10.5281/zenodo.25774111)

### Flagship 3 of 5

The mixed generating polynomial of Witten *r*-spin intersection numbers is not always Lorentzian, so the conjecture that it is, is false.

Answered in full. Lean proof in part: assuming three facts from the literature about the correlators, Lean checks that both counterexamples are not Lorentzian; the geometry is not formalised. Question: Liu, Wei and Xu, 2026. The counterexamples are at *r* = 6.

[Page](docs/solved/liu-wei-xu-witten-mixed-lorentzianity.html), [GitHub](https://github.com/sebthedoc/liu-wei-xu-disproof), [Zenodo](https://doi.org/10.5281/zenodo.25767781)

### Flagship 4 of 5

The scaled universal barrier of the three-dimensional *p*-norm cone is not self-concordant for any finite *p* > 1 other than 2, so Chares’s conjecture is false.

Answered in full. Lean proof of the disproof. Question: Chares’s conjecture, as stated by Pirau and Hildebrand, 2026. Lean 4 checks the disproof for every real p > 1 other than 2, with the barrier taken as the log volume of the dual slice; that this differs from the characteristic-function barrier by the constant log 6 is checked on paper only. Lean does not cover p = 1 or p = infinity, gives no explicit counterexample point, and does not check the paper’s lower bound. Whether another barrier attains the same parameter remains open.

[Page](docs/solved/pirau-hildebrand-chares-3d-p-norm-cone-barrier.html), [GitHub](https://github.com/sebthedoc/pirau-chares-disproof), [Zenodo](https://doi.org/10.5281/zenodo.25768751)

### Flagship 5 of 5

For three variables, complete mixability is characterised exactly for one family of bounded unimodal distributions, a uniform law mixed with a point mass.

Answered in part. Lean proof in part (Wang-Wang assumed). Question: Puccetti and Wang, *Statistical Science*, 2015. The authors of the question had already observed from numerical checks that the known conditions are not sufficient. Added here are the exact characterisation of this family, exact certificates for three densities and Lean checks. Necessary and sufficient conditions for all bounded unimodal distributions remain open. Lean 4 checks the necessary condition and the three counterexample densities, and Theorem 2 and Proposition 3 assuming the published Wang-Wang theorem on monotone densities.

[Page](docs/solved/puccetti-wang-bounded-unimodal-cm.html), [GitHub](https://github.com/sebthedoc/puccetti-wang-cm), [Zenodo](https://doi.org/10.5281/zenodo.25800884)

## What we have found about prices

A price that is kept right by people who are paid for it cannot be exactly right, and in a precise model we can say how wrong it must stay: the mean square of its error is twice what the means to correct it cost. A price can be so hard to beat that each trader, knowing one part of the value, is typically ahead of it by only one per cent, and still be wrong by seven. Better means of correction can end in the worst price. Adding investors does not remove a mistake that they share. A gap can stay open in full view because it closes too slowly to pay anybody for waiting. And no test on the returns of one thing alone can certify that its price is right.

Correctors live on wrong prices, so correction that works leaves its own workers without pay. More correction can keep a price wrong that would have come right by itself. A price can end its error for no other reason than that people expect it to, and the same mistake can come back years later with no new cause. While an error grows fast enough, no bet held against it pays, not even for those who know the value. And however absurd a price is, proof from its payouts has a least wait.

These are theorems. Each holds in a model, under conditions that stand beside it below, and a theorem does not say that a given real price is wrong. No result on this page has passed a test on market data. One prediction was tested and refuted, and it is told here too.

## The results in one table

| Claim | Chapter | Status |
|---|---|---|
| [1. The error settles at twice the cost of correcting it](#1-if-the-means-to-correct-a-price-are-paid-for-in-advance-the-error-settles-at-twice-their-cost) | [4](monograph/what-keeps-right/README.md) | Proved, for hidden errors and news of any kind |
| [2. Hard to beat and still wrong](#2-a-price-that-nobody-in-the-market-can-beat-by-much-can-still-be-far-from-right) | [6](monograph/not-corrected/README.md) | Proved, for hidden errors and normal news |
| [3. Better means of correction can end in the worst price](#3-better-means-of-correction-can-end-in-the-worst-price) | [6](monograph/not-corrected/README.md) | Proved, for hidden errors; no real case known |
| [4. Adding investors does not remove a shared mistake](#4-adding-investors-does-not-remove-a-mistake-that-they-share) | [7](monograph/how-large/README.md) | Proved, for visible errors; also checked in Lean |
| [5. Returns alone cannot certify a price](#5-no-test-on-the-returns-of-one-thing-can-certify-that-its-price-is-right) | [3](monograph/seeing-wrong/README.md) | Proved, for visible errors; example computed |
| [6. A gap can be too slow to be worth correcting](#6-a-gap-can-be-too-slow-to-be-worth-correcting-whatever-its-size) | [6](monograph/not-corrected/README.md) | Proved, for visible errors and bills that run while one waits |
| [7. The cost and the risk can set the error, and not the mistake](#7-the-cost-and-risk-of-correcting-and-not-the-size-of-the-mistake-can-set-the-size-of-the-error) | [7](monograph/how-large/README.md) | Proved, for visible errors that are settled at their value |
| [8. More money can make a gap take longer to halve](#8-more-money-against-a-mistake-can-make-the-gap-take-longer-to-halve) | [8](monograph/how-long/README.md) | Proved for a simplified equation; one prediction refuted |
| [9. It matters when correctors pay](#9-when-correctors-pay-and-not-only-how-much-decides-how-wrong-the-price-stays) | [7](monograph/how-large/README.md) | Proved, for hidden errors; hire at the moment of use as a limit |
| [10. There is a ceiling on what knowledge can earn](#10-all-who-know-better-can-together-earn-only-so-much-however-clever-they-are) | [10](monograph/who-pays/README.md) | Proved, for a contract that pays one or nothing |
| [11. Nearly free trading does not make every price right](#11-nearly-free-trading-does-not-make-a-price-right-if-the-news-jumps-and-one-trader-alone-knows-it) | [6](monograph/not-corrected/README.md) | Proved for every equilibrium; that one exists is known for one kind of news |
| [12. More frequent trading can leave a price less right](#12-more-frequent-trading-can-leave-a-price-less-right) | [4](monograph/what-keeps-right/README.md) | Proved, for one secret and linear rules of trade |
| [13. One condition says when a wrong price can stand still](#13-a-wrong-price-can-stand-still-only-if-its-believers-can-live-on-an-error-that-does-not-draw-in-ever-more-correction) | [6](monograph/not-corrected/README.md) | Proved, for visible errors, without loans, news or chance |
| [14. More correction can keep a price wrong](#14-more-correction-can-keep-a-price-wrong-that-would-have-come-right-by-itself) | [6](monograph/not-corrected/README.md) | Proved, for visible errors in the simplest case; other cases computed |
| [15. Correctors live on wrong prices](#15-correctors-live-on-wrong-prices-so-how-long-they-stay-and-not-how-eager-the-believers-are-sets-the-average-error-of-a-mistake-large-enough-to-keep-them) | [6](monograph/not-corrected/README.md) | Proved, for visible errors with a fixed number of units |
| [16. An error can end only because its end is expected](#16-a-wrong-price-can-end-for-no-other-reason-than-that-its-end-is-expected) | [6](monograph/not-corrected/README.md) | Proved, for visible errors; which outcome comes is proved where the bet is cheap to hold |
| [17. A mistake can come back with no new cause](#17-a-mistake-can-come-back-with-no-new-cause-if-a-few-believers-hold-out-longer-than-what-the-high-price-has-built) | [8](monograph/how-long/README.md) | Return proved, for visible errors; the spacing computed |
| [18. No bet pays while an error grows fast enough](#18-while-an-error-grows-fast-enough-no-bet-held-against-it-pays-not-even-for-those-who-know-the-value) | [7](monograph/how-large/README.md) | Proved, for a short sale held while the error grows |
| [19. Proof has a least wait, and some wrong prices it never reaches](#19-however-absurd-the-price-of-a-lasting-thing-is-proof-from-its-payouts-has-a-least-wait-and-some-wrong-prices-it-can-never-reach) | [3](monograph/seeing-wrong/README.md) | Proved, for proof from prices and payouts |
| [20. Two causes, harmless apart, keep a price wrong together](#20-two-causes-each-too-weak-to-keep-a-price-wrong-can-do-it-together) | [10](monograph/who-pays/README.md) | Proved, for small errors; much of it is old |
| [21. A smaller mistake can last longer](#21-a-smaller-mistake-can-last-longer-and-add-up-to-more) | [12](monograph/what-helps/README.md) | Proved, if the chance of an end rises fast enough with the size |
| [22. No cheaper way to pay correctors](#22-no-way-to-pay-those-who-correct-a-price-is-cheaper-than-to-raise-every-gain-and-every-loss-of-theirs-by-the-same-share) | [12](monograph/what-helps/README.md) | Proved, for hidden errors and normal news |
| [23. Orders move a price when nobody knows](#23-orders-move-a-price-also-when-nobody-knows-anything-and-prices-and-orders-need-not-show-it) | [9](monograph/fast-moves/README.md) | Proved; the first part is known in substance |
| [24. Unchecked errors take over below a line](#24-knowledge-that-builds-on-itself-stays-sound-only-if-enough-of-what-is-used-gets-checked) | &ndash; | Proved; checked in Lean; a theorem about a model |

## Words and letters

A price is right, relative to stated information, if it equals what that information leads one to expect of the later payments, discounted for time and for risk. The error is the distance from that value. It is *visible* if the information is public, and *hidden* if only some people have it or could get it at a cost. A *corrector* is anybody who trades against an error. The *typical* error is the root of the mean square.

In the results on hidden errors (1, 2, 3, 9, 10, 11, 12 and 22) the price is the best estimate that the public can make from the total of all orders. The orders of people who know nothing special are random and are called the noise. Nobody asks for interest or for pay for risk. There $\mu_t$ is the value at the time $t$, $p_t$ is the price, $V$ is the mean square of $\mu_t-p_t$ over the life of the market, and $V_0$ is what $V$ would be if nobody traded on knowledge. In the results on visible errors (4 to 8 and 13 to 21) the value is the best public estimate, without interest or pay for risk, except that results 18 and 19 count the return that people ask for. In results 13 to 17 the right price is put at 1, so that an error of 0.5 means a price half too high. *Believers* are people who hold a mistake about the price, and *units* are the houses, shares or other things that are traded. Result 23 is about markets in which nobody knows more than the public. In results 13 to 23 each letter means what is said beside it there.

*Capacity* is the means to trade: money, credit and people. With the capacity $T$, orders at the rate $x$ cost $x^2/(2T)$ for each unit of time, so twice the pace costs four times as much. The numbers in the examples are invented. The sources stand in full in the chapters.

"Verified in the ledger" means that an AI session has read or derived the proof again and that the statement has not changed since; the name in brackets finds the record in the [public ledger](verification/ledger/README.md). Result 4 is checked in full by the proof assistant Lean, within its assumption on demand, and one step of result 5. For result 7 the older text reports a check that takes the demand of the correctors as given; its files are not in the repository. The others rest on proofs in prose. For results 13 to 23: the ledger has readings of the theorems behind results 13 (`z:thm:cond`, `z:thm:amount`), 14 (`z:thm:keep`, `z:thm:boom`), 15 (`w:thm:mean`, `w:thm:both`), the first half of 19 (`lw:thm:wait`) and 23 (`wn:thm:same_law`, `wn:thm:cap`). Where a reading asked for changes, they were made before print. The others had no record in the ledger when this was written; their texts say who has read them.

## The results

### 1. If the means to correct a price are paid for in advance, the error settles at twice their cost

This holds if very many small traders know the value, do not mind risk, and may each hire capacity in one amount, once and for good, at the same cost for each unit, and if the error would be larger without them. "Error" is its mean square here.

*In a market.* Let the cost be such that an error of 9 per cent, if it lasted, would just pay it. Then the price stays wrong by typically 9 per cent. It does so if it would be wrong by 30 per cent without correctors, and also if it would be wrong by 60. If the cost becomes four times as high, the typical error doubles to 18 per cent.

*Exactly.* Let $k$ be the cost of a unit of capacity for a unit of time. If $2k \lt V_0$, there is exactly one equilibrium, and in it

$$
V=2k
$$

If $2k \ge V_0$, nobody hires capacity. The news may follow any law with $0 \lt V_0 \lt \infty$ that does not depend on the noise, and the strength of the noise does not enter. No other traders do better: if at least one hires capacity, then for any number of them, with any strategies and any rule by which the price answers the orders, $V \ge 2k$ as long as each covers their costs, hires one amount for good, and leaves neither the hiring nor the amount to chance. The others do not see how much anybody has hired.

*Known, and ours.* That some error must remain if knowledge costs money was shown by Grossman and Stiglitz (1980). A factor of two was known for a single round of trade among people who fear risk (Verrecchia, 1982; Kyle, 1989). Ours are the equality for news of any kind and the same number as a lower limit for all strategies.

*Proof.* [Chapter 4](monograph/what-keeps-right/what-keeps-prices-right.pdf), Section 4.3.6; Theorem B.2 of the [appendices to *How wrong can a price be?*](proofs/from-the-works/how-wrong-can-a-price-be-appendices.pdf). The ledger has it as verified (`cl:thm:law`). An earlier wording of the lower limit was false, since it did not exclude a lottery over the amount; a reader found this and it was mended.

*Measurements.* We found none of the cost of capacity, so $2k$ has no size in per cent for a real market.

*What it does not say.* The number two belongs to this contract. With another cost of trading, another kind of bill (result 9), or correctors who do not know the value themselves (result 2), something else is left.

### 2. A price that nobody in the market can beat by much can still be far from right

This holds if each of many small traders knows only one part of the value, normally distributed news about every part keeps arriving and fades at one rate, nobody minds risk, and capacity must be hired for good.

*In a market.* A firm has ten independent parts of equal size, and each trader knows one. Without trade the price would be wrong by typically 30 per cent. Traders come until each is ahead of the price by only 1 per cent, which just pays the cost. The price is then still wrong by 7.1 per cent, relative to what they know together. With two parts it is 3.5. Each trader guesses that what the others know tends to offset their own part, and holds back.

*Exactly.* Let there be $m \gt 1$ independent parts of equal size, with the same amount of capacity behind each, a public that sees nothing but the total of the orders, and a steady market in which orders are linear in what the traders know. For $0 \lt 2k \lt V_0/m$ there is exactly one such equilibrium in which all parts are treated alike. The mean square of each trader's lead over the price is $2k$. The error $V$ has a closed form, and as $k$ becomes small against $V_0$, with $m$ fixed,

$$
V\approx\frac{3}{2^{4/3}}\left((m-1)\thinspace 2k\right)^{2/3}V_0^{1/3}
$$

So if the cost falls to an eighth, the lead falls to about a third and the typical error only to a half.

*Known, and ours.* That such traders hold back had been found by computation for a few large ones (Foster and Viswanathan, 1996; Bernhardt, Seiler and Taub, 2010). Ours are the exact error with many small traders and paid capacity. A power of this kind was known in other settings (Kyle and Obizhaeva, 2019). There is also a market in which prices do gather all the parts: a few traders, no cost, one fixed value and a last day (Ostrovsky, 2012).

*Proof.* [Chapter 6](monograph/not-corrected/why-correction-fails.pdf), Section 6.4.1, and [Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.3.8; Theorems 4.1 and 4.6 of [*Hard to beat and still wrong*](monograph/not-corrected/background/hard-to-beat-and-still-wrong.pdf). Verified in the ledger (`pa:thm:law`, `pa:thm:closed`).

*Measurements.* Few actively managed American share funds earn back their costs (Fama and French, 2010). Our result leads one to expect this, but so does the view that prices are right, so it decides nothing.

*What it does not say.* Not that every hard price is wrong. It says that "nobody can beat it" is no proof that it is right. Somebody who knew all the parts could beat this price by far, so it lasts only where putting them together is dear.

*How far this can go.* The error of result 2 belongs to one kind of equilibrium. A limit holds in any of them. Let the value be a sum of $m$ parts that are uncorrelated, of mean zero and of equal size, and let $V_0$ be its variance. Let each kind of trader know the price and its own part, let trading costs be as in result 1, and let no kind gain by hiring more, so that the mean square of its lead over the price is at most $2k$. Then, for any law of the parts and any price that rests on public information,

$$
V\le k+\sqrt{k^2+2k(m-1)V_0}
$$

With one part this is $2k$, as in result 1. For $k\le V_0/(2m)$ a market with one round of trade, normal news, and a market maker who sets the price at what the public expects and takes the rest of the orders reaches the limit. In the example the limit is 5.5 per cent with two parts and 9.5 with ten, against 3.5 and 7.1 above. As the cost falls, the limit falls with its square root and the error of result 2 with its power 2/3. The limit needs uncorrelated parts that add up. If the value is the product of two independent signs, no kind can expect anything, and the error stays at $V_0$ however small the cost is.

*Known, and ours.* For prediction by two parties with bounded additive parts, Collina and others (arXiv 2504.06075, 2025, Theorems 3.3, 3.6 and 3.8) showed that if neither can improve on a forecast, the forecast is close to the best that both could do together, with a square-root rate that cannot be improved in general. So the rate is not ours. Ours are the exact constant for $m$ uncorrelated parts of equal size, without bounds on the parts, and a market that reaches it. We found no earlier statement of this form.

*Proof.* Checked by the proof assistant [Lean](proofs/lean/core-results/Result2Limit.lean) in the language of vectors (two theorems, the limit and the example that reaches it); the step to random variables and to the market is on paper.

### 3. Better means of correction can end in the worst price

This happens if those who lose to the correctors give up at a loss below what a perfectly right price would cost them, and the correctors are many, small, and do not reckon with that.

*In a market.* A price would be wrong by 30 per cent without correctors. The people who trade against them cut their trading in a straight line as their losses grow, and give up at four fifths of the largest loss. As capacity gets cheaper, the error falls step by step to 18.1 per cent. One more small step, and the error is 30, as if nobody had ever known better. Until then the price gives no warning, since it has only been getting better.

*Exactly.* News is normally distributed and arrives at the variance rate $\Sigma$, and its effect fades at one constant rate. Those who lose choose the strength of their trading once and for all, by the loss for each unit of trading that they expect. It changes without jumps and does not rise with that loss, it is positive below a loss $L$, and it is zero from $L$ on. Correctors take it as given. A perfectly right price would cost them $\sqrt{\Sigma}$, and $0 \lt L \lt \sqrt{\Sigma}$. The least mean square that they can bear is

$$
V_L=V_0\left(1-\frac{L^2}{\Sigma}\right)
$$

The public sees only the orders. Correctors know the value and do not mind risk. Each may hire one fixed amount of capacity, for good and not by lot, at the cost $k$ for a unit of time whether it is used or not, and they come as long as it pays, with $0 \lt 2k \lt V_0$. If $2k \gt V_L$, there is exactly one market with trade, and its error is $2k$. If $2k \le V_L$, there is none, and the error is $V_0$. So as the cost falls through $V_L/2$, the error jumps from $V_L$ up to $V_0$.

*Known, and ours.* That a market can break down in this circle was known for one fact and one informed trader (Mendelson and Tunca, 2004), and that cheap knowledge can drive the others out of a market was known too (Fishman and Parker, 2015, read in part). Ours are news that keeps arriving, the size of the error, and the jump with its condition.

*Proof.* [Chapter 6](monograph/not-corrected/why-correction-fails.pdf), Section 6.4.2; Theorems 3.1 and 4.1 of [*When correction stops*](monograph/not-corrected/background/when-correction-stops.pdf). Theorem 3.1 is for a given amount of capacity and is verified in the ledger (`st:thm:close`). Theorem 4.1 is verified too (`st:thm:entry`), after a reader had found that the setting did not say that the public sees only the orders.

*Measurements.* We know of no market that has been shown to stand beyond this border. There are signs that people who lose seldom stop, and where they bear even the cost of a right price the border is gone.

*What it does not say.* That the market must be open above the border. For any given amount of capacity an empty market fits too (Theorem 3.1), and we have not shown that free entry rules it out. It compares lasting states and does not say how fast anybody leaves. Correctors who come one after another and do reckon with the answer stop in time, in the example at an error of 26 per cent. And it is about hidden errors. For a visible error a model of ours has correction that ends itself in another way; whether that happens in any real market is open (Chapter 6).

### 4. Adding investors does not remove a mistake that they share

This holds if each person's demand is in proportion to their mistake, with a fixed amount of money behind it, and correctors can take only a given amount. What counts is the money on each side, and not the number of heads.

*In a market.* A story makes investors with 60 million value a share 20 per cent too high, or at other times 20 per cent too low. Others with 20 million always bet against it, and 20 million more are indifferent to it. The net 40 million make mistaken demand for shares worth 8 million. Correctors take 3. If each million that is left moves the price by 1 per cent, the gap is on average at least 5 per cent. Everybody also has a mistake of their own, typically of 30 per cent. With a hundred equal investors the average gap is between 5 and 8 per cent, and with a million between 5 and 5.03.

*Exactly.* Let $f$ be the shared mistake, $B$ the net money behind it (each person's money times how far they lean on it, added up), $K$ the most that the correctors take, and $\lambda$ the move of the price for each unit that is left over. Let $E|f|$ be finite. Private mistakes are zero on average whatever $f$ is, are uncorrelated with each other, and have a limited variance. Then for any number of investors the average size $G$ of the gap satisfies

$$
G\ge\lambda\thinspace E\max(|Bf|-K,\thinspace 0)
$$

$G$ is never below this limit. It tends to it as the money is spread so widely that even the largest investor's share of it goes to zero, with $B$ and the total fixed. If one investor keeps half of the money, more small ones need not bring it there.

*Known, and ours.* Jack Treynor wrote in 1987 that market efficiency is a premise and not a conclusion, since investors may share their errors. That the share of the mistaken counts, and not their number, is in the model of De Long and others (1990). The mathematics is Jensen's inequality. Ours is the limit with correctors in it, and what follows from it for a crowd of any size.

*Proof.* [Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.3.1; Theorem 5.2 of [*A billion investors*](monograph/going-wrong/background/a-billion-investors.pdf). Verified in the ledger (`cr:thm:comp`). The same theorem, as Theorem A.6 of the appendices, is [checked in Lean](proofs/lean-from-the-works/README.md).

*Measurements.* The money behind a shared mistake has not been published for any market, as far as we found. One figure speaks against a large effect: at one American broker, from 1991 to 1996, the times at which two clients bought were hardly alike (a correlation between 0.0002 and 0.002, our conversion of figures of Kumar and Lee, 2006). Mistakes that come and go with such trades, and are no more alike than they are, would not by themselves make the price of a whole market absurd ([Chapter 5](monograph/going-wrong/README.md)). In the choice of which share to trade, clients of brokers were more alike, from about 0.01 to 0.16 (our conversion of published figures). About a mistake that people have long held, such figures say nothing.

*What it does not say.* Nothing about why people share a mistake. If they learn from the price and know how far they lean on it, a crowd can under strong conditions lose it (Chapter 4).

### 5. No test on the returns of one thing can certify that its price is right

For a record of any length and an error of any size, there is a speed of fading so slow that no test on these returns finds the error noticeably more often than it raises a false alarm. This is proved for normal and independent news and mistakes, one rate of fading and nobody who corrects.

*In a market.* A share moves by typically 4 per cent a month on news. Its price is off by typically 16 per cent, and half of an error is gone after 69 months. Somebody has fifty years of monthly returns and allows a false alarm once in twenty. The best test that there is finds the error with a chance of 6.5 per cent, against 5 if there is nothing to find. After 500 years the chance is 16 per cent.

*Exactly.* The best public estimate moves in independent normal steps with the variance $\sigma_\xi^2$. The error is a stationary normal process with the mean square $v$, independent of these steps, of which the share $\vartheta$ is left after each step, with $0 \lt \vartheta \lt 1$. A return is here the change of the price from one step to the next. It then has the variance $\sigma_r^2=\sigma_\xi^2+2(1-\vartheta)v$. If $2(1-\vartheta)v \le \sigma_\xi^2$, every test that uses $n$ returns and raises a false alarm with the chance $\alpha$ finds the error with a chance of at most

$$
\alpha+\sqrt{\frac{D}{2}}
$$

where $D$ measures how far apart the two laws of the $n$ returns are (the relative entropy of the law with the error to that of a right price), and

$$
D\le n\left(\frac{v}{\sigma_r^2}\right)^{2}\frac{(1-\vartheta)^3}{1+\vartheta}
$$

For fixed $n$ and $v$ the bound on $D$ goes to zero as $\vartheta$ goes to one. A right price is taken here as one whose returns are independent, normal and of the same variance.

*Known, and ours.* That the usual tests have little chance against slow errors was shown by Lawrence Summers (1986). The nearest result that we know is about a general family of tests (Blough, 1992, read in abstract only). Ours is an explicit limit for every test, in one pair of models.

*Proof.* [Chapter 3](monograph/seeing-wrong/seeing-a-wrong-price.pdf), Section 3.5.1; Theorem 11.2 of [*A billion investors*](monograph/going-wrong/background/a-billion-investors.pdf). Verified in the ledger (`cr:thm:tests`). Lean has checked the last step of the arithmetic. The chances in the example were computed.

*Measurements.* The result is itself about what measurements can show. James Poterba and Lawrence Summers (1988) estimated a large passing part in the prices of whole markets, and could not reject that there is none.

*What it does not say.* It does not cover a test that also sees dividends or pools many shares. It says nothing against setting a price beside something of known value, which is where gaps have been measured.

### 6. A gap can be too slow to be worth correcting, whatever its size

This holds for a corrector whose bill runs also while there is no gap, and who must decide before seeing one. If no news disturbs the bet and gaps are typically twice as large, a careful person holds half as much and runs the same risk for the same gain. The size drops out, and the speed is left. News only lowers what the work is worth.

*In a market.* Let mistakes halve in 3.5 years. To somebody of ordinary caution the work is worth at most 3.7 per cent of their wealth a year. If data, staff and time cost them 4 per cent a year, they do not take it up, whether gaps are typically 5 per cent or 50. With gaps of typically 30 per cent in a single share that moves by 25 per cent a year on news, it is worth only about 0.7 per cent.

*Exactly.* Let the gap be a normal process that is drawn back to zero at the constant speed $\nu$, long in motion, and independent of the news. Let the corrector be small, trade without fees, borrow freely, leave on a day that has nothing to do with the gap or the news, and have a constant relative risk aversion $\gamma \gt 1$. Nobody else corrects. The bill is the share $\chi$ of their wealth a year. The work does not pay if

$$
\chi\ge\frac{\nu}{2(1+\sqrt{\gamma})}
$$

Without news no lower limit would do for somebody who can stay long enough. In the example $\nu=0.2$ and $\gamma=3$.

*Known, and ours.* How fast the wealth of such a person can grow was known (Föllmer and Schachermayer, 2008; Boguslavskaya and Boguslavsky, 2003; both read in part). We read it as a highest bill, and did not find that in print.

*Proof.* [Chapter 6](monograph/not-corrected/why-correction-fails.pdf), Section 6.3.2; Theorem 4.1, and Proposition 4.2 for the example with news, of [*How long can a mistake last that everybody sees?*](monograph/how-long/background/how-long-can-a-mistake-last.pdf). Both passed a reading (ledger, record V-03239). It asked for corrections elsewhere in the text, one of them in a remark after Proposition 4.2, and the changed words were compared afterwards (V-07666, linked in V-07799). The table of examples was run again.

*Measurements.* The chapter has none that bears on it. Whether any real market is left alone for this reason is open.

*What it does not say.* Whoever can come when a gap has opened, and leave again, is not bound by this. A chance that the whole gap is paid out raises it. And that nobody comes is one possible outcome; we have not proved that it is the only one.

### 7. The cost and risk of correcting, and not the size of the mistake, can set the size of the error

This holds if anybody may come who pays a cost and accepts a risk, decides before seeing how large the error is, and is paid the value at the end, and if the mistake is large enough to draw somebody. A larger mistake then draws more correctors and leaves the same error.

*In a market.* The bill for one bet is as bad as losing 1 per cent of one's wealth for certain. The value swings by 30 per cent until it shows, and correctors have a relative risk aversion of 2. Then a typical error of 6 per cent remains. If the value swings by 20 per cent, 4 per cent remains. Nobody had to say how many people are mistaken, or by how much.

*Exactly.* Correctors know the best public estimate. They weigh the mean of a gain against $g/2$ times its variance, the bill is worth a sure loss of $\chi$, and the payment has the variance $\omega^2$, all three positive. In the example $g$ is the relative risk aversion divided by wealth and $\chi$ is 1 per cent of wealth, so wealth drops out. The payment comes with a surprise that is independent of all mistakes. Demand is linear, the net supply is zero, and the number of correctors is treated as continuous. If $V_1$ is the mean square of the error without correctors, positive and finite, then in the only equilibrium a mean square of

$$
\min\left(V_1,\thinspace 2\chi g\omega^2\right)
$$

remains.

*Known, and ours.* For one common mistake and normally distributed values the condition that decides who comes was known, for market makers (Grossman and Miller, 1988). Ours is what it leaves of the error for a crowd of any size and any split of the money.

*Proof.* [Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.3.3; Theorem 7.2 (d) of [*A billion investors*](monograph/going-wrong/background/a-billion-investors.pdf). Verified in the ledger (`cr:thm:risk`).

*Measurements.* One study points to the market of result 4 instead, in which the amount of money counts: gaps between American government bonds and a package with the same payments tended to narrow in months in which the money of hedge funds grew (Fleckenstein and others, 2014).

*What it does not say.* If correctors are not paid the value but must sell to the next buyer, they can leave far more, or not come at all. The error includes what correctors ask for bearing the risk of the bet, and some would call such a price fair.

### 8. More money against a mistake can make the gap take longer to halve

This is proved for a simplified equation, for a mistake that everybody knows and that fades by itself, when the correctors borrow little, are short of money, and are held back by their own caution. More money then makes the gap smaller at every moment, and lengthens the time in which it halves. Still, the gap is down to any given size sooner, or at the same time. If a limit on what they may hold binds them instead, the gap closes faster than the mistake as long as the limit binds.

*In a market.* A crowd has pushed a price from 100 to 130, and half of the mistake fades in 8.3 months. The bet swings by 25 per cent a year, the bill is 1 per cent of wealth a year, and the risk aversion is 3. With ample money against the mistake the gap is 15.9 points at the start and takes 15.5 months to halve. Ten times that money would change neither number.

*Exactly.* The mistake $f$ fades smoothly at the constant speed $\nu$. Correctors are alike and small, with the relative risk aversion $\gamma$. They pay the share $\chi$ of their wealth a year while they are in, and nothing for each unit held, and no limit on what they may hold binds them. The bet swings by $w$ a year. Mistake, gap and $w$ are shares of the value, so 30 points in the example are 0.3. No day or right closes the gap, and no new money comes from outside. Correctors then ask that the gap fall by $h=w\sqrt{2\gamma\chi}$ a year. Write $x=\nu f/h$. Let $K$ be the wealth of all correctors, and let the others sell shares worth $A$ for a rise of the price by 1, that is by the whole value. Money is ample if $\nu K/(\gamma Aw^2)$ is at least $x-1-\ln x$. With ample money and $x \gt 1$ the gap is

$$
e=\frac{h}{\nu}\left(1+\ln\frac{\nu f}{h}\right)
$$

and if $\nu f \le h$ nobody comes and the gap is the mistake. That the simplified equation is the right one for correctors who borrow little is worked out and not proved.

*Known, and ours.* That a gap can become smaller and live longer at once was known, for another reason (Kondor, 2009), and so was it that beyond a certain amount more money changes nothing (Gromb and Vayanos, 2002). The rule by which correctors come is in substance in Gârleanu and Pedersen (2018). That both signs can stand in one model, by what holds the correctors back, we did not find in print, in a search in which most sources were read in passages only.

*Proof.* [Chapter 8](monograph/how-long/how-long-errors-last.pdf), Section 8.3.5; Theorems 6.1 and 7.1 of [*How long can a mistake last that everybody sees?*](monograph/how-long/background/how-long-can-a-mistake-last.pdf). A reader derived both again, and they passed (ledger, record V-03239); the corrections it asked for were elsewhere in the text.

*Measurements.* Against. By this model a large gap loses the same number of points a year whatever its size, where money is ample. Published figures on closed-end funds [refuted that](#what-failed).

*What it does not say.* Not that money for correction is bad: whoever has to buy meanwhile is better served by the smaller gap. Why a mistake fades, and how fast, is put in and not explained.

### 9. When correctors pay, and not only how much, decides how wrong the price stays

If capacity is hired for good, before the error is seen, the bill fixes the mean square of the error. If it is hired when the error is seen, the bill sets a limit that the error never exceeds. This holds for correctors who know the value and do not mind risk, if outsiders can come unseen, in small amounts and for a finite time; the mean square is met exactly if those already there do not lose together.

*In a market.* Let the cost of capacity be such that an error of 3 per cent just pays it. If capacity is hired for good, the typical error is 3 per cent. If the same capacity can be had at the moment of use, at the same price, no error is ever larger than 3, and for a value that wanders like a random walk the typical error is 1.73. If the value has only two levels, more than 6 per cent apart, next to nothing is left, as a limit that no market reaches.

*Exactly.* With the cost $k$ for a unit of capacity and a unit of time, and trading costs as above, if capacity is hired for good from the first date on by many small correctors who do not lose together, and $V_0 \gt 2k$,

$$
V=2k
$$

and if it is hired at the moment of use, and no outsider can gain by coming, then almost surely, at almost every date

$$
|\mu_t-p_t|\le\sqrt{2k}
$$

Both hold for news of any kind with $V_0 \lt \infty$. If capacity is leased in advance for a limited time, the mean square averaged over the capacity in use is still $2k$, for any news. The mean square over the life of the market is then $2k$ if the market is steady, and can be another number if it is not. For a random walk there is a competitive equilibrium in which the error is spread evenly over that range, so that $V=2k/3$. It is meant as the limit of hire for ever shorter times.

*Known, and ours.* The width of the band and the share of a third were known for a price that is quoted by a fixed rule (Milionis, Moallemi and Roughgarden, 2023). We find them for a price that learns from the orders, and set the kinds of bill side by side.

*Proof.* [Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.3.7, with a table of fifteen kinds of bill in Section 7.6; Theorem 3.1, Proposition 3.4 and Corollary 3.7 of [*When the terms change*](monograph/how-large/background/when-the-terms-change.pdf). Verified in the ledger (`gl:thm:entry`, `gl:prop:level`, `gl:cor:band`), after corrections.

*Measurements.* We found no study that says which contract real correctors have. So doubling a fee and looking at the error is no simple test of result 1.

*What it does not say.* Which contract a market will have, or that correctors can always get means at the moment of need.

### 10. All who know better can together earn only so much, however clever they are

This holds on average and before fees, for a contract that pays one or nothing, if its price is always the best public forecast. The limit is how much cover the other traders give, times how much there is left to learn.

*In a market.* A contract starts at 50 cents. What the others buy or sell, net, in ways that nobody could foresee, is typically 1,000 contracts. Over its life the mean squared miss of the price falls from 0.25 to 0.16. All who knew more then earn at most 300 dollars together, on average. With a perfect last price the same sum would allow 500.

*Exactly.* Let $M_0$ and $M_1$ be the mean squared miss of the price at the start and just before the payment, and $S$ the root of the expected total variance of the noise. The expected gain $G$ of all informed traders together satisfies

$$
G\le S\sqrt{M_0-M_1}
$$

The public sees the size of the noise at each moment. The noise itself is a run of small independent pushes, new also to those who know the outcome. Its size may answer to prices, news and past trades. Orders are placed at a rate and not in single blocks.

*Known, and ours.* For one trader and a normal value the number was known from Kyle (1985), and that such gains can be read from how price and orders move together is known too. Ours is the limit for all who know together, whatever they know. For news that keeps arriving [Chapter 4](monograph/what-keeps-right/README.md) has a limit for each unit of time.

*Proof.* [Chapter 10](monograph/who-pays/winners-and-losers.pdf), Section 10.7; Theorem 3.2 of [*Who wins, and what can be seen from outside*](monograph/who-pays/background/who-wins.pdf). Verified in the ledger (`wi:thm:contract`).

*Measurements.* With published numbers the limit rules out very little, because the size of the noise is not published. Some rules that use only public records have earned money. In this market they could not, so the price there may not have been the best public forecast, or it was luck or pay for a risk.

*What it does not say.* It fails for somebody who learns of the orders of others before they arrive, and it does not count what can be gained from visible errors.

### 11. Nearly free trading does not make a price right, if the news jumps and one trader alone knows it

This holds in every equilibrium, if the public is not told that a jump has happened. The trader earns more by hiding than by telling, and no way of setting the price can take that gain away.

*In a market.* A share is worth 110 or 90 and switches between the two at equal rates. One trader sees it. As the charge for each unit traded goes to zero, 38.6 per cent of the mean square of the error is still left, so a typical error of 10 falls only to 6.2.

*Exactly.* The value returns to its mean at a constant rate and is moved by news with independent and stationary steps, a finite variance and jumps. One trader who does not mind risk sees it and pays the charge $\kappa$ for each unit traded. The public sees only the total of the orders, and the noise is independent of the news and does not react to the trader. Orders are placed at a rate, and the start has a finite mean square. Then there are numbers $\kappa_0 \gt 0$ and $c \gt 0$, which depend only on the law of the news, such that in every equilibrium with $0 \le \kappa \le \kappa_0$

$$
\liminf_{H\to\infty}\frac{1}{H}\int_0^{H}E(\mu_t-p_t)^2\thinspace dt\ge c
$$

If the news is steady and normal instead, starts from its usual spread, and $k=\kappa^2/2$ is at most $V_0/15$, the long-run error of every equilibrium is at most $3.26\thinspace(kV_0^2)^{1/3}$, which does vanish with the charge. The switching share is a case of its own, with its own theorem.

*Known, and ours.* That steady news is priced almost at once when trading is frequent was known (Chau and Vayanos, 2008), and so was it that one trader may leave a lasting error for some smooth news (Sadzik and Woolnough, 2021). Ours is that hidden jumps leave one in every equilibrium.

*Proof.* [Chapter 6](monograph/not-corrected/why-correction-fails.pdf), Section 6.4.5; Theorem 9.1 of [*When correction stops*](monograph/not-corrected/background/when-correction-stops.pdf), verified in the ledger (`st:thm:jumps`); for the switching share Theorem 6.11 of [Part 6 of the book](proofs/parts/the-theory-part-6-news-that-jumps.pdf); for steady news Theorem 5.31 of [Part 5](proofs/parts/the-theory-part-5-the-cost-of-trading.pdf) (`cr:thm:cube`), verified again in its changed part.

*Measurements.* We know of no study that isolates this in a market.

*What it does not say.* That an equilibrium exists is known here only for the switching share. If a second trader knows the same and can answer at once, accurate prices become possible again. If jumps are small and frequent, little error is left.

### 12. More frequent trading can leave a price less right

This holds for one secret that comes out on a random day, if learning it costs a fee, all can see who has paid it, and nobody decides by lot. Rivals who know the same thing race each other. The faster they can trade, the less there is for two, so only one comes, and one takes their time.

*In a market.* A secret is worth about 707,000 euros to one insider who trades without a pause, and learning it costs 100,000. With 16 auctions in the average life of the secret two people come, and the typical error over that life is 34 per cent of the first. With 256 auctions only one comes, and it is 58 per cent.

*Exactly.* The secret is normal with the variance $\Sigma_0$ and comes out at the rate $\nu$, independent of everything else. Auctions are held at intervals $\Delta$, with independent normal noise, and the price after each is the best public estimate. At least two people could enter. Nobody minds risk, all decide once at the start, and those who enter play the only equilibrium in which orders are linear in the present error. If the fee lies strictly between what each of two would earn and what one alone would earn, exactly one enters, and the mean square of the error over the life of the secret satisfies

$$
\frac{V}{\Sigma_0}=\frac{1}{3}+\frac{11}{9}\thinspace\nu\Delta+O(\Delta^2)
$$

Every fee below what one could earn without a pause lies in that range once auctions are frequent enough.

*Known, and ours.* That two who know the same race each other is due to Holden and Subrahmanyam (1992), and the share of one third to Caldentey and Stacchetti (2010). Ours are how many come, for almost every fee, and what that does to the error.

*Proof.* [Chapter 4](monograph/what-keeps-right/what-keeps-prices-right.pdf), Section 4.3.10; Theorem CC.3 of the [core text](proofs/core-text/the-core-text.pdf), verified in the ledger (`core:thm:III`).

*Measurements.* The chapter names no study that has tested it.

*What it does not say.* Not that frequent trading is bad in general: with either number of insiders held fixed, the price in the example gets better. If nobody can see how many have entered, the range of fees with a single insider shrinks to nothing as auctions become more and more frequent.

### 13. A wrong price can stand still only if its believers can live on an error that does not draw in ever more correction

This holds for an error that everybody can see, if believers win others by talk or through the high price, do not borrow, and in time give up, while nothing happens by chance and no news comes. If besides the number of units is fixed and the correctors' money lasts, the point at which the bet against the error stops paying sets how large the error can stay, and the amount of their money does not.

*In a market.* People give up a belief after one year on average. At the right price a believer wins one person in two years, and more as the error grows. Such a belief needs an error of about 10 per cent to live on. If correctors stop at 9 per cent, because a smaller error does not pay the bill for the bet, the belief starves and the price becomes right. If they stop at 15, and the number of units is fixed, their money lasts and enough people believe already, the price stays 15 per cent too high. In both cases each does what pays, and nobody is short of money.

*Exactly.* Let the right price be 1 and the price $1+e$. Everybody together could push the price up by $v$. Believers give up at the rate $a$, and one believer wins others at the rate $b(e)$, which is bounded and continuous and does not fall in $e$. In the long run an error $e$ calls out new units that take $N(e)$ off the price. A bet of one unit against the error costs $h$ a year and earns $ye$. With one unit of money a corrector can hold $L$ units, and the share $\delta$ of the money drains away each year. Correctors stake all they can while the bet pays more than its bill, and nothing when it pays less. Their money keeps its size at the error

$$
e_c=\frac{h+\delta/L}{y}
$$

Write

$$
G(e)=b(e)\left(1-\frac{e+N(e)}{v}\right)
$$

An error above zero at which everything can stand still exists if and only if $G(e)\ge a$ for some $e$ with $0\lt e\le e_c$. If the high price also wins people by itself, $G$ has one more term, and the statement is the same. For its size, let people be won by believers only, let the number of units be fixed and the correctors' money last ($\delta=0$), so that they stop at $e_0=h/y$. Let $b$ be concave with $b(0)\lt a$, let $Lv\lt 1$, and let $G$ be above $a$ just between two errors $e_1$ and $e_2$. If $e_0\lt e_1$, the error goes to zero from every start. If $e_0\gt e_1$ and the push at the start is above $e_1$, the error goes to the smaller of $e_0$ and $e_2$, however little money the correctors have, as long as they have some. The money sets only the time.

*Known, and ours.* Models of beliefs that spread from person to person, and of slow supply, are in print. What we add is the condition that joins believers, new units and correctors. We did not find it where we looked, and most of the works near it were read in passages only.

*Proof.* Proved, in a model with invented figures: Theorems 3.1 and 6.1 of [*Can more correction keep a price wrong?*](monograph/not-corrected/background/can-more-correction-keep-a-price-wrong.pdf); in the form used here Theorem 2.1 of [*When does a wrong price last?*](monograph/not-corrected/background/when-does-a-wrong-price-last.pdf).

*Measurements.* None of the numbers that decide has been measured. After all outcomes were known we held a wider account, of which this model is the core, against 43 published findings that speak against results of ours. It fits 6, fits 6 in part, does not fit 31, and explains none of the 43 better than accounts already in print. Among those against it: new units do little to close the gaps of exchange-traded funds (Petajisto, 2011), and when small American shares became dearer to trade, their prices moved less at earnings news, and not more, so dearer correcting did not make errors larger there (Lee and Watts, 2018, a working paper).

*What it does not say.* That an error which can stand still will last. If belief lives only on its own error, small beginnings die, and with new units or money that drains away even a larger error may end. Loans to believers can keep an error alive in another way.

### 14. More correction can keep a price wrong that would have come right by itself

This happens if a high price calls out new units that outlast the belief, and if correctors with ample and lasting money sell only while the bet pays. Believers must still replace themselves at the small error, and each must not win so many others that the mistake would stand anyway. A boom ends in the flood of units that it has called out. Correctors hold the price a little too high, the flood never comes, and the belief lives on.

*In a market.* Each believer wins six others through the high price, if nothing stands against it. Beliefs last two years on average and new units ten. Without correctors the error shoots up to about 10 (eleven times the value) and is over after some seven years. With ample correctors who stop at an error of 0.5, it stays at 0.5 for as long as their money does. The boom is worse for those who live through it. Added up over time, the small error passes it after 79 years.

*Exactly.* Let people be won only through the price, at the rate $\gamma e$ and out of a limited crowd, and give up at the rate $a$. Let units answer at once and in a straight line, so that what they take off the price grows by $\kappa e$ a year and wears off at the rate $\omega$, with $\omega\lt a$. Write $n=\gamma/a$ and $n_0=1+\kappa/\omega$. If nobody corrects, nobody buys because the price has risen, no units are missing at the start, and

$$
n\le n_0^2\left(1-\frac{\omega}{a}\right)
$$

every error ends in finite time and does not come back, except for one that stands still exactly and for starts on one single path, both only if $n\gt n_0$. Now let correctors with ample and lasting money stop at $e_0$, and let believers at that error win more than they lose while they alone carry it and its units ($n\gt n_0$, and $e_0$ below the error that could stand by itself). If the push of the believers is at least $n_0e_0$ at the start, and the units then take no more than $(\kappa/\omega)e_0$ off the price, the error is $e_0$ at every later date.

*Known, and ours.* The pattern is known from forests, where spraying against an insect can keep a small outbreak going (Clark and others, 1979, a computed model), and from epidemics among people who are partly immune (Pulliam and others, 2007). What we add is the case of a price and a proof of both halves. We did not find it where we looked.

*Proof.* Proved for this case, in a model with invented figures: Theorems 5.1 and 5.2 of [*Can more correction keep a price wrong?*](monograph/not-corrected/background/can-more-correction-keep-a-price-wrong.pdf). With talk, late units or other shapes the end without correctors is computed only. In the example belief begins smaller than the theorem asks, and that it comes into its reach is computed too.

*Measurements.* None, and we know of too few cases in print to test it. The studies named under result 13 are reasons not to expect the case to be common. In a laboratory two of six people who knew better were enough to bring prices to the right level (Kluger and Wyatt, 2004, read in summary), where our correctors would stop short of it.

*What it does not say.* That correction is bad in general. If units wear out as fast as beliefs do, or faster, correctors only make the standing error smaller, for errors close to it (under conditions on the shapes). If they come too late, the boom ends as without them (computed). And somebody who holds the price at the value until the belief has gone, without asking whether it pays, ends such a mistake.

### 15. Correctors live on wrong prices, so how long they stay, and not how eager the believers are, sets the average error of a mistake large enough to keep them

This holds over many years for a mistake that renews itself, if the number of units is fixed, nothing happens by chance, and correctors hold their bets also while nothing is earned. Correction that works leaves its own workers without pay. They go, and the mistake grows again from what is left of it.

*In a market.* If 5 per cent of the correctors' money leaves in a year, and a price of twice the value would earn them 20 per cent a year on it, the price is on average a quarter too high, however eager the believers are. This is so if new money does not follow past gains, and if the mistake left alone would grow past a quarter. More money at the start mostly buys quiet years. If correctors stay twice as long, the average error is halved, as long as the mistake left alone would grow larger than the average was before.

*Exactly.* Let the price never be below the value 1, and let $e$ be the error. Correctors stake $L$ units for each unit of money while there is an error, or as many as hold the price at the value. A unit earns $ye$ a year. The share $\delta$ of the money leaves each year, and new money follows past gains with the strength $c\ge 0$ and a finite mean delay. Believers give up at a steady rate, are won in proportion to the error out of a limited crowd, and can push by at most $v$, with $Lv\lt 1$. If the money neither dies out nor grows without limit, the mean error over a long time is

$$
e_m=\frac{\delta}{Ly(1+c)}
$$

If each believer would win more than one other while few believe and nobody corrects, and no believers come from outside, let $E$ be the full size to which the error then grows without correctors. A mistake that has not ended has the smaller of $E$ and $e_m$ as its mean error in the long run. If $e_m\gt E$, the correctors die out beside an error that is visible and pays.

*Known, and ours.* That money leaves those who bet against wrong prices after losses is from Shleifer and Vishny (1997), and that prevention which works removes its own reason is known from vaccination (Geoffard and Philipson, 1997). Both were read in summary only. That a fund lives in the long run only if its money grows by nothing on average is an old way of reasoning. We add what follows for the size of the error. No wider search was made.

*Proof.* Proved, in a model with invented figures: Theorems 2.1 and 2.2 of [*Who stays to correct?*](monograph/not-corrected/background/who-stays-to-correct.pdf).

*Measurements.* None. Nobody has measured, as far as we know, how fast correctors leave an error that lasts, and we have not held this result against published studies.

*What it does not say.* Why correctors leave: that is put in. If they can put the price right at the start, stay at least as long as believers do, and no believers come from outside, the mistake ends for good (for $c=0$). If the error also swings by chance, a short argument, which is not a theorem of the text, says that its average is larger (again for $c=0$).

### 16. A wrong price can end for no other reason than that its end is expected

This holds in a model in which a belief needs a wrong price to live on, the number of units is fixed, correctors are small, have ample and lasting money and foresee the path of the price, and a bet pays slowly against the time in which people give up. While the figures of the market stand still, the same error can also stay for ever from the same start.

*In a market.* Correctors hold an error at 15 per cent, where the bet just pays its bill. Now all of them come to expect the end. A bet then pays more than it costs already today, because the price will fall. They bid the price down at once, to an error of about 6 per cent. On that the belief cannot live. It starves, the error goes to zero, and all were right to expect it. Nobody had to agree on anything, and no corrector lost.

*Which of the two comes.* Two answers are left only while the figures of the market stand perfectly still. Let them move by chance, however little, and with a fixed number of units exactly one path is left. If a bet against the price is cheap to hold (its yearly bill and its yearly pay are both small), a mistake then lasts only if, even at the right price, enough people would join to replace those who leave. If belief shrinks at the right price, the end wins, however strongly a large error pulls people in. That pull matters only for how cheap the bet must be. The end spreads: in very bad figures belief dies whatever people think, in figures a little better correctors know that these may soon slip into the bad ones, and so they press the price down today. Three things carry this. Correctors have ample money and do not mind risk. The figures can become so bad that belief dies whatever people think, and all see them and know this. And the figures have no upward trend that is large against their chance. If the bet is dear to hold, a mistake that lives only on its own error can last (derived and computed, not proved).

*Exactly.* Take the market of result 13 with a fixed number of units, $\delta=0$, and $b(e)=b_0+\beta e$ with $b_0\lt a$. Let correctors foresee the whole path of the price, have money for every stake that the path asks for, and be able to hold only few units for each unit of money ($L(v+1)\lt 1$ is enough). Let $e_0=h/y$ lie between the two errors $e_1$ and $e_2$ at which $G(e)=a$, with $G$ above $a$ between them, and let the market rest at $e_0$. Hold $e_0$ fixed, so that the bill $h$ moves with the pay $y$. To stay there for ever is a foreseen path. And there is a $y_1\gt 0$ such that for every pay $y$ below it there is a second foreseen path from the same start: the error drops at once below $e_0$, falls on, and goes to zero. If the pay is above

$$
y_2=\max\frac{e\thinspace(a-G(e))}{e_0-e}
$$

taken over $0\lt e\lt e_1$, no foreseen path that starts with a push above $e_1$ ends the error.

For which of the two comes, let $u$ be what the figures add to the growth of belief. It moves by chance without a trend, everybody sees it, and it can wander anywhere. Correctors do not mind risk. That one path is left is proved for a fixed number of units, if the share of believers also moves a little by chance of its own and never passes the whole crowd, and if the slope of $b$ is bounded. For the condition at the right price, let $b$ be bounded and continuous, and let the price stay positive. Take a level $u_1$ and a small error $m\gt 0$ with

$$
b(0)\lt a-u_1,\qquad b(m)\lt a-u_1
$$

If the bill $h$ and the pay $y$ are both small enough, the error is at most $m$ whenever $u\le u_1$, on every path that correctors can rightly expect. How small they must be does not depend on how large the chance is. This holds also if new units answer the price in a straight line, $N(e)=re$, provided that $h/y$ stays bounded when $r$ is 1 or more. That such a path exists when units answer is not shown. For the other side, let the number of units be fixed and $b$ be concave. If, in the figures of the day, belief grows both at the right price and at the error $h/y$, the mistake lasts as the chance becomes small, whatever the pay is.

*Known, and ours.* Crises that come because they are expected are an old subject in work on currencies (Obstfeld, 1994, and earlier work named there). That a little common chance leaves one outcome is a known type of result (Frankel and Pauzner, 2000, not opened by us; Burdzy, Frankel and Pauzner, 2001; Guimaraes, 2006; He and Xiong, 2012), and that an outcome spreads step by step from states in which it is certain is the known way in which such models choose (Morris and Shin, 1998; Frankel and Pauzner, 2000). That foresight moves an end forward is in Salant and Henderson (1978), Krugman (1979) and Flood and Garber (1984). What we add is an end of this kind for a belief that lives on its own error, with no number of people who must act together. We did not find it where we looked. We add too the condition at the right price, and for that one we made no search.

*Proof.* Proved, in a model with invented figures: Theorem 5.2 of [*When does a wrong price last?*](monograph/not-corrected/background/when-does-a-wrong-price-last.pdf). That chance leaves one path is Theorem 6.1 there, for a fixed number of units. The condition at the right price is Theorem 6.2, and the other side Theorem 6.3. The figure of 6 per cent is computed. For a pay between the two borders nothing is proved, and where the border lies when the bet is dear to hold is derived and computed, not proved.

*Measurements.* None, and no case is offered. In other models a little private doubt often leaves only one of two such outcomes (Morris and Shin, 1998). Here it does not, if everybody sees the price exactly and stakes answer it at once, because the price tells what others know (derived, not proved; that a visible price can do this is known from Angeletos and Werning, 2006, and Hellwig and others, 2006).

*What it does not say.* When the end comes, or which of the two comes in a real market. A large error where belief shrinks at the right price would mean that one of the three things fails, or that the bet is dear to hold. When units answer and the bet is not that cheap, it is open which path chance leaves. While the figures stand still, an error that has rested for years does not end later on a path that everybody foresaw for certain: that takes a change of mind that nobody foresaw, or one that people reckoned with only as a chance. If the belief spreads even at the right price, such an end cannot happen as long as the figures stay so.

### 17. A mistake can come back with no new cause, if a few believers hold out longer than what the high price has built

A high price leaves a stock behind, such as houses, new shares or mines, and this stock can press the price down to the value while many still believe. The end is then only a pause if some believers give up more slowly than the stock wears out. This holds in a model in which the high price wins the believers, correctors are small, and somebody takes the surplus at the value.

*In a market.* Most believers give up after about a year and a few after twelve, and what was built lasts seven. The mistake is over and the price is right, for decades. Then the same mistake returns, although nothing has happened. In this example, which is computed with a limited number of people and nobody betting against the price after the first fall, it does so about every 34 years, and for nine tenths of the time there is no error at all. So a long quiet time does not show that a mistake has been unlearnt.

*Exactly.* New believers are won in proportion to the error, and new units come at once. A fixed share of each new group, above zero, gives up at the slow rate $a_2$ and the rest at a faster rate above $\omega$, the rate at which the units wear out. If $a_2\lt\omega$, no end lasts. With no other drop, no news and no units from elsewhere, the error is above zero again after at most

$$
\frac{1}{\omega-a_2}\thinspace\ln\frac{V}{F_2}
$$

years. Here $V$ is what the units take off the price at the end, and $F_2$ is what the slow believers then add to it. An end lasts if and only if the belief that is left never again passes the units that are left.

*Known, and ours.* That new supply limits how long a bubble lasts is in Glaeser, Gyourko and Saiz (2008). That epidemics can return when immunity wears off is known. What we add is the border between the slowest believers and the stock. We did not find it, in a small search.

*Proof.* That the mistake returns is proved, in a model with invented figures: Theorem 5.1 of [*What ends a mistake that feeds itself?*](monograph/how-long/background/what-ends-a-mistake-that-feeds-itself.pdf). That it goes on returning, and how often, is computed, with a limited number of people and nobody betting against the price after the first fall. In 220 markets drawn by chance the returns went on in 126 and died down in 94.

*Measurements.* None: nobody has measured, for one mistake, how fast its slowest believers give up and how fast the stock wears out. In a model of property without believers, endless swings are more likely when buildings do not last long (Wheaton, 1999, read in summary).

*What it does not say.* When a mistake will return in a real market. Correctors who foresee the falls cut the booms down if their bill is small. In the two examples computed the error then stayed near its standing level for as long as was computed, with a higher mean than with nobody betting.

### 18. While an error grows fast enough, no bet held against it pays, not even for those who know the value

This holds for a short sale that is held while the error grows, of a thing that pays out for ever, and it holds whatever the size of the error. Who sells short is spared the return that the price is too high to give. But if the price runs away faster than the value, the seller loses more than that.

*In a market.* A thing pays 3.5 per cent of its value a year, and a bet against it must bring 0.5 per cent a year for each unit of money in it before anybody makes it. If the error goes from 40 to 50 per cent of the price within two years, it grows nearly eight times too fast for a bet to pay. That changes only for somebody who gives the end a chance of more than about 17.5 per cent a year.

*Exactly.* Let $x$ be the part of the price that is error, between 0 and 1, and let it grow by $g$ a year. The thing pays out the share $d$ of its value a year, and the return that investors ask for is $d$ plus the growth of the value. Those who know the value expect with a chance of $m$ a year that the whole error ends at a stroke. A bet must bring $A$ a year for its fee, its bill and the risk that it cannot hedge, with $0\le A\lt d$. At any moment at which

$$
g\gt\frac{(d+m-A)^2}{4(d+m)}
$$

a short sale brings less than $A$ a year on average.

*Known, and ours.* That it can be unwise to bet against an error that others will push further is in De Long and others (1990), and for an error of a given size the condition is that of Abreu and Brunnermeier (2003). We add the payouts and the bill, and from them a speed above which no size of error is enough. We did not find that speed in print, in two short searches.

*Proof.* Proved, in a model with invented figures: [Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.8, Theorem 7.8.1.

*Measurements.* None. We have not held the section against published studies.

*What it does not say.* Somebody who can wait for the top does better, if they can tell the top. Once the error has stopped growing, those who know the value can earn on it, if it is large enough to pay the bill.

### 19. However absurd the price of a lasting thing is, proof from its payouts has a least wait, and some wrong prices it can never reach

The first half holds for a thing that pays for ever, if the return that people ask for is known and the news in payouts is lasting, for the claim that the price is right now because payouts grow faster than usual. The second half holds for a whole kind of things that is dear alike while nobody knows what return people ask for, and for things that pay nothing yet, promise no date and have no twin with the same payouts.

*In a market.* A thing is fairly priced when it pays 4 per cent of its price a year. If it costs twice as much, payouts must grow 2 points a year faster to make the price right. If it costs a thousand times as much, still less than 4. Payouts wander by more than that from year to year, here by 10 per cent. So proof has no even chance before 17 years at any price, and at twice the value before 68. If payouts are steady the wait is short: with a yield of 6 per cent and payouts that wander by 5, it is 8 years at twice the value.

*Exactly.* Let $d$ be the usual payout as a share of the value, and let the logarithm of the payout wander by $s$ a year, normally distributed. A price at $M\gt 1$ times the value is right if payouts grow faster than usual by

$$
\delta=d\left(1-\frac{1}{M}\right)
$$

which is below $d$ however large $M$ is. Take any test on the record of prices and payouts that rejects a right price with a chance of at most $\alpha$, and let $z$ be the point that a standard normal number passes with the chance $\alpha$ (1.645 for one in twenty). There is an account by which the price is right now, with this growth, that the test has no even chance of rejecting, although payouts in truth grow as usual, before

$$
T=\left(\frac{zs}{\delta}\right)^2\gt\left(\frac{zs}{d}\right)^2
$$

years. No rule by which the price moves shortens this. Now take many things that share an unknown return. If all of them need the same extra growth $\delta$, no test on all their prices and payouts, for any number of years, finds the mistake more often than it raises a false alarm.

*Known, and ours.* That prices can be tested only together with a view of the return that people expect was written by Fama (1970, 1991). That a price fixes the growth that it asks for is Gordon's formula, and Jung and Shiller (2005) test whether such growth comes. That large errors can hide in returns is in Summers (1986). Things have been ordered before by how surely their value can be found or how hard it is (Shleifer and Vishny, 1997; Hirshleifer, 2001; Baker and Wurgler, 2007). We add the least wait and an order by how long proof takes. We did not find these in print, in one search each, and some works near the subject could not be opened.

*Proof.* Proved, in a model with invented figures: [Chapter 3](monograph/seeing-wrong/seeing-a-wrong-price.pdf), Sections 3.5.4 and 3.5.5; Theorem 1.2 of [*Why an absurd price cannot be refuted in time*](monograph/seeing-wrong/background/least-wait.pdf); Theorem 3.1 and Corollary 3.2 of [*Which wrong prices can be found out, and which cannot*](monograph/seeing-wrong/background/which-wrong-prices.pdf). The years in the example are computed.

*Measurements.* None: we know of no measurement of how long real mistakes took to be refuted.

*What it does not say.* It does not bind somebody who knows the value in another way: from a twin with the same payouts, from what it costs to build another one, or from a day on which a known sum is paid. The claim that the price was right all along can be refuted sooner. And proof is not the same as an end. A price can fall although nobody has proved anything.

### 20. Two causes, each too weak to keep a price wrong, can do it together

This holds for small errors on both sides of the value, if the makers of a thing answer its price late enough. The first cause is a mistaken belief that wins less than one new believer for each one lost. The second is late supply that answers the price less strongly than demand does. Each dies out alone. Together they can keep the price swinging between too high and too low.

*In a market.* Each believer wins 0.9 others through the price. Supply answers half as strongly as demand. Beliefs and extra units both last a year on average. If new units come more than about 3.6 years after the order, a small error does not die but grows into swings. Whoever looks at each cause by itself finds it harmless, and is wrong about the price.

*Exactly.* Let $n$ be the number of new believers that one believer wins by holding the price up. Let $r$ be the long-run answer of supply to the price, divided by that of demand while the push of the believers stays the same. Units come a fixed time after the order. If

$$
n+r\le 1
$$

every error dies out, however late the units come. If $n+r\gt 1$ with $n\lt 1$ and $r\lt 1$, there is a delay below which every error dies out and above which errors grow, in swings from too high to too low and back.

*Known, and ours.* Most of this is old. That two causes can be calm apart and swing together was shown by Bélair and Mackey (1989), for late supply and consumers who remember past prices. The sum is the old condition of the hog cycle for the demand that is left after the feedback, and the mathematics is in Freedman and Kuang (1991). We add the reading by believers and their successors, and a count of who pays.

*Proof.* Proved, in a model with invented figures: [Chapter 10](monograph/who-pays/winners-and-losers.pdf), Section 10.8.1; Theorem 4.1 of [*Harmless apart, not together*](monograph/who-pays/background/harmless-apart.pdf). The delays are computed from its formula.

*Measurements.* The number $n$ has been measured for no market that we know of, so we name none. Swings of this kind look like those of late supply alone, so that a price swings is no sign of a mistaken belief.

*What it does not say.* If building times differ much, the causes must be stronger, and for some spreads of building times even very long delays bring no swings. If large errors win people more readily than small ones, a large error can swing below the border. People who know the value and always take a large enough share of the error end the swings. If their money is limited, they are sure to stop small swings only.

### 21. A smaller mistake can last longer, and add up to more

This can happen if the error is ended by its own size, if the chance of its end rises faster than in proportion to the size, and if nothing else ends errors often enough. A remedy that takes away the size then takes away a part of the end.

*In a market.* Buyers have 75 of their own for a thing worth 100 and borrow the rest. They fail when the payout, which wanders by about 10 per cent a year, no longer pays the interest. If lenders give half of the price, the price is 50 per cent too high and stays so for 58 years on average. A stricter limit of 40 per cent halves the error, and it lasts 139 years. Size times years was 29 and is 35. A limit of a third brings an error of 12.5 per cent for 196 years, and the product is 25. The middle step made the sum larger, and the long step made it smaller.

*Exactly.* Let an error of the constant size $e$ end with the yearly chance $\delta+a(e)$, where $a(e)$ comes from its size and $\delta$ does not. After an end the price is right for $R$ years on average, and then the error returns with the same size. A slightly smaller error lowers the mean error over long times if

$$
\frac{1}{R}+\delta\gt e\thinspace a'(e)-a(e)
$$

and raises it if the sign is the other way round. Here $a'(e)$ is the slope of $a$. If $a(e)$ rises in proportion to $e$ or more slowly, the right side is never above zero, and a smaller error is never more error over time.

*Known, and ours.* That a stricter limit on loans can lengthen a bubble, and that a measure which shortens it then belongs beside the limit, is in Gai and Haworth (2024). There the bubble grows larger, and here the error is smaller. We add the condition. It is a short calculation, and we did not find it where we looked.

*Proof.* Proved, in a model with invented figures: Theorem 2.1 and, for the loans, Proposition 5.1 of [*When does a smaller mistake last longer?*](monograph/what-helps/background/when-does-a-smaller-mistake-last-longer.pdf). What it means for remedies is in [Chapter 12](monograph/what-helps/README.md), Section 12.2.1.

*Measurements.* How fast the chance of an end rises with the error has been measured for no market that we know of. Against a simple reading: in a model of Doblas-Madrid and Lansing (2014, a draft read in part) looser lending makes bubbles last longer, and not shorter.

*What it does not say.* No law makes smaller errors last longer. Error times years is not harm: a high error that breaks can do more damage than a low one that stays. If something else ends errors often enough, such as a right to be paid the value, a small step helps too, except at some sizes close to one at which an error would break at once. And where people who know the value can bet at any moment and have the money, a high error that is expected to end soon would pay them, so there a smaller error can last less long.

### 22. No way to pay those who correct a price is cheaper than to raise every gain and every loss of theirs by the same share

This holds for a hidden error with normally distributed news, if the value becomes known later or a later figure is right on average and cannot be moved by the correctors, capacity is hired for good, the correctors know the value, are many and small, and enter freely, and the other traders do not trade less because they lose more. Money for being present, shared equally, buys nothing if anybody may enter, however small, and money for capacity costs more than it must.

*In a market.* Without extra pay the correctors leave a certain typical miss (result 1), and the other traders lose what the correctors live on. Let every gain and every loss of the correctors be doubled, at the cost of the other traders. The typical miss is halved. In the example the others lose about 2.2 times as much as before (2.1 times with the figures of Chapter 12), and no other way of paying reaches the same accuracy for less.

*Exactly.* Let the price be the best public estimate, let trading costs be as in result 1, and let nobody foresee the news or the noise. Let the value $\mu_t$ return to its mean at the rate $a$, driven by normal news of the variance $\Sigma$ a year, and let the noise in the orders be independent of it and have the fixed strength $\sigma_z$. With $k$ and $V$ as in result 1, every way to pay that covers the bills of the correctors, is paid by the other traders, and tells the public nothing makes them lose at least

$$
\sigma_z\sqrt{2k\left(\frac{\Sigma}{V}-2a\right)}
$$

for each unit of time, if nothing is decided by lot at the start. If every gain and loss is raised by the share $\rho$, and $V_0$ is above the error that follows, free entry leads to

$$
V=\frac{2k}{(1+\rho)^2}
$$

and the others lose exactly the least amount. The smaller miss comes for news of any kind. The loss is the least possible only for normal news: for news that jumps between two levels the rule cost up to about 12 per cent more than the least (computed).

*Known, and ours.* That pay which depends on later information can steer how strongly people act on what they know is in Angeletos and Pavan (2009), with another aim. A special case, with one round of trade and penalties as the only means, is in Carré, Collin-Dufresne and Gabriel (2022). The same idea in other models is in Miller, Resnick and Zeckhauser (2005) and in Pavan, Sundaresan and Vives (2026, a working paper). We add the least loss over all ways to pay and the rule that meets it. We did not find these in what we opened. To settle on an average of prices as a guard against pushing is an old idea (Cita and Lien, 1992, seen as a record only; Hillion and Suominen, 2004), and that traders with short horizons can agree on information that has nothing to do with the value is in Froot, Scharfstein and Stein (1992). That reports checked only against each other can be faked together is known from Kong and Schoenebeck (2019). The pay rule on later prices, with its statement on pushing, was not found in what we opened.

*Proof.* Proved, in a model with invented figures: Theorems 1 and 3 and Proposition 4 of [*The best way to pay those who correct prices*](monograph/how-large/background/best-pay.pdf). For a value that nobody ever sees: Theorems 1, 3, 4 and 5 of [*Can one pay for right prices when nobody ever sees the value?*](monograph/how-large/background/never-seen.pdf). For the two worse rules: Theorems 7, 10 and 11 of the first text. [Chapter 12](monograph/what-helps/README.md), Section 12.11.1, tells it in words.

*Measurements.* None.

*If nobody ever sees the value.* Then the pay can be settled on a long average of later prices, with weights that make up for the known speed at which the value returns to its mean. For normal news, with every order under the rule and correctors who all learn the news at the same time, every error $V$ below $2k$ that is also below the error without correctors is then an equilibrium, at the least loss (for very small errors not the only one). This assumes too that orders move the price in a straight line and that correctors receive their gains at the price. Nobody without knowledge who comes on top of the correctors gains by pushing the price, whatever their capacity, as long as all their accounts are under the rule and whoever sets the price does not react to the push. A group of the correctors themselves gains nothing by moving the price either, if at least half of all the correctors' capacity stays outside it and trades as before. Two other rules are worse. A small sum for each unit traded wasted money in computed examples, and pay on one later price lets a large enough group gain by pushing that price, as long as the others trade as before.

Three things break the rule. The first is a hidden account: whoever pushes with one account outside the rule and collects with one under it gains, once their capacity is large enough. The second goes deeper. If all who should know the news agree on an invented story and trade on it as they would on the truth, the record looks perfect, the payers pay in full, and the price is further from the value than with no correctors at all. No rule that sees neither the value nor the payouts can tell them from honest correctors. If such people bear all the costs that honest ones bear, and the honest earn no profit, they lose exactly what the honest get from payouts while they hold the thing. If all gains come from selling on, that is nothing. If they then save any cost at all, no such rule that covers the bills of honest correctors is safe. The third is the cost of learning the value: to keep inventing from paying, it must be covered by the part of the trading gains that comes from payouts.

*What it does not say.* That real markets are like this one: orders move the price in a straight line in it, and nobody who sets the price suspects a push. What the least safe error is for a share or a house has no single answer in the model: it depends on hidden orders, on who bears which cost, and on how long things are held. The small sum for each unit traded can be milked without limit if trades between a person's own accounts are free. If those who pay leave when they lose too much, there is a least error again. And deals with a partner outside the rule could collect the raise without moving the price, so every trade must be under the rule; how to secure that is not studied.

### 23. Orders move a price also when nobody knows anything, and prices and orders need not show it

An order moves a price because somebody behind it may know something. If in truth nobody does, it moves the price for nothing. This holds in a model in which people set the price as the best estimate from the total of all orders, as if somebody knew. Until the value is shown, no test on prices and total orders can then tell a market where somebody knows from one where nobody does.

*In a market.* A new kind of thing is traded, and everybody thinks that somebody must know what it is worth. Nobody does. Orders come by chance, the price follows them, and as long as all are sure that somebody knows, the error grows about with the root of the time. What limits it is doubt. If people think rightly that somebody knows in half of such cases, the typical error where nobody knows is at most half of the spread of the value.

*Exactly.* For the first part, let the logarithm of the value be a random walk that is shown to all at dates that have nothing to do with it. In one market a single person knows it and buys at a rate in proportion to the gap between value and price. In the other nobody knows. The orders of the others are the same steady noise in both, and prices are set as if somebody surely knew. Then prices and total orders follow the same law in both markets up to the next date. For the second part, let somebody know something in the share $g$ of all markets, with $g\lt 1$, let the value have the mean zero and the variance $\sigma^2$, and let every price be right on average given what people see. In the markets where nobody knows, nothing that anybody sees is related to the value. There the mean square of the price, which is all error there, is at most

$$
\frac{g}{4(1-g)}\thinspace\sigma^2
$$

*Known, and ours.* The first part is known in substance (Back and others, 2018). The second makes the old bound of Shiller (1981) and LeRoy and Porter (1981) four times as sharp for this case, by one line of algebra.

*Proof.* Proved, in models with invented figures: [Chapter 9](monograph/fast-moves/fast-moves-without-news.pdf), Section 9.3.2; Theorems 2.1, 2.4 and 5.1 of [*When nobody knows*](monograph/fast-moves/background/when-nobody-knows.pdf). That the person who knows would trade by the rule in the first part is assumed and not shown to be best.

*Measurements.* Forecasts were fixed before the studies were searched. None has found support, most could not be tested, and one study can be read as speaking against.

*What it does not say.* That nobody knows in any given market. Whoever sees single orders or accounts sees more than this record. And errors for nothing can be large only if somebody does know in nearly all markets of the kind, or if people trust the price more than they should.

### 24. Knowledge that builds on itself stays sound only if enough of what is used gets checked

This is a theorem about a model. Everything starts from one result without error. Further results arrive one at a time. Each uses a fixed number of earlier results, picked at random with all of them equally likely. Each has some chance of containing an error. A result is sound if there is no error in it, or in anything it uses, directly or through a chain. Its author checks each result it uses with a given probability, decided by chance and not by choice, and a check removes an error in that result's own step for good. All the picks, checks and errors are independent.

With two results used by each new one, the dividing line is a check on half of them. With five, it is four in five. Above the line the number of sound results grows in proportion to output. Below it, sound results become a vanishing share. The line does not depend on how often errors are made, as long as they are made at all.

*Exactly.* Let each result use $k\ge 2$ earlier results, drawn independently and uniformly from all before it (the same one may be drawn twice). Let each drawn result be checked with probability $d$, independently, and let each new result be flawed with probability $\varepsilon$, where $0<\varepsilon<1$. Let $S_N$ be the number of sound results among the first $N$, together with the flawless starting result, after the $N$-th has arrived. If $d>1-1/k$, there is $c>0$, depending on $k$, $d$ and $\varepsilon$, with $E S_N\ge cN$ for all $N$. If $d<1-1/k$, then $E S_N/N\to 0$. The case $d=1-1/k$ is not settled here.

*Why.* A flaw that is never checked stays. An old result goes on being used, so it gets many chances to be checked, but below the line a few old flaws survive in every large collection with high probability. Almost every later result then builds on one of them, directly or through a chain.

*Known, and ours.* The question how much checking keeps errors from taking over a growing body of results was studied by Ben-Eliezer, Mikulincer, Mossel and Sudan ([arXiv 2211.12301](https://arxiv.org/abs/2211.12301)) and by Brandenberger, Marcussen, Mossel and Sudan ([arXiv 2309.05638](https://arxiv.org/abs/2309.05638)). Their checks search back through earlier results and remove what they find, and they give sufficient conditions for errors to die out. The random graph is the one in Janson's count of ancestors ([arXiv 2302.12467](https://arxiv.org/abs/2302.12467)), where the number $1-1/k$ also appears. Here a check repairs one step, and the question is how many results stay sound. In this form we found no earlier statement of the threshold. Our search was not exhaustive.

*Proof.* [Checked in Lean](proofs/checking-threshold/CheckingThreshold.lean) (theorem `checking_threshold`; the file states the model, has no `sorry`, and uses the standard axioms only).

*What it does not say.* It is not a measurement of any field. It assumes that old results stay in use as much as new ones. If only recent results are used, the conclusion can change: our simulations and an informal argument, not a proof, suggest that then only checking everything keeps sound results growing. It assumes one error rate, checks that never fail, and that one error anywhere below a result spoils it. Below the line the number of sound results may still grow; only their share goes to zero. It says nothing about whether authors who choose for themselves would check enough.

## What they say together

What drives a price towards the right value is pay. Whoever knows better earns by trading against the error, and the trade removes it. This force is real, and in our models it is strong: where many people know the value and commit their means before they see the error, a price can end as near to it as the cost and the risk of the work allow, however large the error would be without them (1, 7).

The same force explains why an error can stay. Pay comes from the error, so correction stops while some of it is left. What is left can be small, or it can be most of the error, and the theorems say what decides:

- *what each person knows*, all of the value or a part (2);
- *who pays*, and whether they put up with it (3);
- *how much money* stands on each side, where money is limited (4);
- *how fast* the error goes away by itself, and whether the bill runs meanwhile (6, 8);
- *when* the bill falls due (9);
- *how many* know the same thing (11, 12);
- *what the belief lives on*, and where the bet against it stops paying (13, 14, 16);
- *how long people stay*, those who correct (15) and those who believe (17);
- *how fast* the error grows, and how long proof takes (18, 19).

Several of these results turn on what ends an error, and not on how large it is. An error may end by its own size, by what it has built, or because its end is expected. Whoever takes away the size may take away the end (14, 21). And causes that are harmless one by one need not be harmless together (20).

Three things that are often taken as signs of a right price are none in these models: that there are many investors (4), that nobody in the market can beat the price by much (2), and that returns look fair (5). And more of a good thing does not always help. Cheaper correction, more money and more frequent trading each make the price better in some of these markets, and worse, or slower to halve its error, in others (3, 8, 12).

This is not yet one theory. The results on hidden errors belong together, and so in part do those on visible ones: one condition says when such an error can stand still if it lives on belief (13), and results 14 and 16 grow out of it. We have no proof that joins the two, and we do not use a result on one kind as an argument about the other.

## What failed

*Our rule for the size of an error could not be confirmed.* For visible errors it divides the yearly cost of holding by the share of the gap that goes away each year. We fixed it and its inputs, and then held it against ten published cases, most of whose outcomes were known to its author. Seven of them bear on visible errors, and we set these apart only after we knew the outcomes. Our rule came within a factor of three in five of the seven, and a plainer one, cost divided by the speed of payment, in four. Our lead rests on two cases that depend on a speed which nobody has measured and which we had set ourselves. Without them the plainer rule does better. No case could test the rule for hidden errors. ([Chapter 7](monograph/how-large/the-size-of-the-error.pdf), Section 7.3.12.)

*Our prediction on how fast large gaps close was refuted.* By result 8 a large gap should lose the same number of points a year whatever its size. Before we collected any figures we wrote down what would count: the yearly gain from betting on closing gaps should grow less than half in proportion to their size. For 462 American and Canadian closed-end funds from 1985 to 2001 it grew more than in proportion. Where the discount is 10 per cent larger, the gain is about 14 per cent larger (our arithmetic from the figures of Flynn, 2005, a working paper, before the costs of trading). The figures cover only funds that still existed in 2001, and the test cannot tell whether the rule failed or our guess about the pay for risk that went into it. It should not be put forward as a law of real gaps. ([Chapter 8](monograph/how-long/how-long-errors-last.pdf), Section 8.3.7.)

*Published changes of cost gave our laws no support.* The laws say with which power an error should grow as correction becomes dearer. For the episodes that we chose, the predictions were powers from one third to one. Three episodes could be read, where we had asked for four, and their powers ran from -1.7 to 0.32. The only published figure we could read that touches hidden errors counted against us, by a rule that we had fixed beforehand: a power of -0.23, with a standard error of 0.11 ([Chapter 7](monograph/how-large/README.md)). No study gives the whole cost of a corrector, so this does not refute the laws. It does refute the claim that published changes of fees and taxes show them. ([*The record*](monograph/open/background/the-record.pdf) and [*Who wins*](monograph/who-pays/background/who-wins.pdf), Section 14.)

[*The record*](monograph/open/background/the-record.pdf) lists more ideas that were false, empty or already known.

## What is not known

- Whether any of these results holds in a real market. What is missing is above all measurements: what correctors pay and when, how much money stands ready, and how alike the mistakes of investors are, weighted by money.
- Whether the correction of a visible error ends itself in any real market. In a model of ours it can, under stated conditions; above all, a sharp fall of the price must teach the crowd and a small one must not, which is assumed and not measured ([Chapter 6](monograph/not-corrected/README.md)). Three laboratory studies speak against the use of this result: where it was made easier to bet against a price that was too high, the overpricing tended to end sooner, not later.
- One theory for both kinds of error.
- How large a given error will become, how long it will last, and what will end it. Nobody can say this beforehand, as far as we have found.
- Why people come to share a mistake, and which mistake it will be.
- How many others one believer wins, at a right price and at a wrong one, and how fast believers and correctors leave. Results 13 to 17 and 20 turn on these numbers, and nobody has measured them for any market, as far as we know.
- Whether an error stays or ends, where both can happen because of what people expect and the bet against it is dear to hold (16).
- How to keep those who are paid for right prices from hiding accounts or agreeing on an invented story, where nobody ever sees the value (22).

More of them, and what is being tried, is on the page [Open questions](https://sebthedoc.github.io/the-price-of-being-right/open-questions.html). Each chapter ends with its own.

## Where to go on

The [monograph](monograph/README.md) tells all this in fourteen chapters, with the sources in full. [How it is checked](HOW_IT_IS_CHECKED.md) says who read the proofs, and what no machine has checked. The proofs were written and read by AI, and no independent human referee has examined them. If you find a missing condition, an earlier source or an error, please [tell us](CONTRIBUTING.md).

## Open problems solved

We have solved 236 published open problems in this field (183 in full and 53 in part), with proofs checked in Lean in whole or in part; each entry says which. [Browse the full list, including the original statements, theorems, and Lean files.](OPEN_PROBLEMS_SOLVED.md)

See also [Disagreements with published statements](DISAGREEMENTS.md) for cases where a result here contradicts a published theorem or stated claim.
