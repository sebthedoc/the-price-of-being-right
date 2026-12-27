# 1. Introduction

What is a right price, why can a price stay wrong, and what do we add to what is known?

Consensus in existing literature: *Disputed.* That prices are hard to beat is widely agreed. How often and how far they are wrong has been argued about for decades, and we know of no generally accepted theory that explains both. Ours: one frame that puts the same questions to errors that everybody can see and to errors that only some can see.

Text: Written.

## The question

On 2 March 2000 the American firm 3Com sold a small part of its subsidiary Palm to the public. It had promised to hand the rest to its own shareholders within the year, about one and a half shares of Palm for each share of 3Com. That evening a share of Palm cost 95 dollars, so a share of 3Com should have been worth at least 145. It cost 82 (Lamont and Thaler, *Journal of Political Economy*, 2003). Anybody could do the sum. Even so it is disputed: one later study holds that from the middle of March the fee for borrowing scarce Palm shares, with doubt about the handover, explains the prices but for a few days (Cherkes, Jones and Spatt, a working paper, 2024).

A price is right, relative to a stated set of information, if it equals what that information leads one to expect of the later payments, discounted for time and for risk. The error is the distance from that value. What nobody could foresee is a surprise and no error. Whoever knows better than the price can earn by trading on it, and the trade pushes the price towards the value. So the chapter asks what a right price is, why a price can still stay wrong for a long time, and what we add to what is known.

## The short answer

Correction is work, and it has to be paid for. An error is visible if it is one relative to public information. In Fama's terms the market then fails to be efficient in the *semi-strong form*, apart from a bubble about which nobody is mistaken. Such an error can stay because nobody has looked, or because whoever trades against it needs money, bears risk and may have to wait (the *limits of arbitrage*). An error is hidden if it lies between the value given public information and the value given what some people hold or could get at a cost. Some error of this kind must remain where knowledge costs money and only trading pays for it. We call everybody a corrector who knows better than the price and trades on that. In the strict sense of the word an arbitrageur bears no risk, and most correctors do. Nobody can say beforehand how large a real error will become or how long it will last.

What we bring is one frame and, in models, answers to parts of it. We put four questions to both kinds of error: why does a price go wrong, what prevents its correction, how wrong can it be, and how long can that last? For hidden errors we prove how much must remain if very many small traders who know the value and do not mind risk may hire the means to trade for good, at a fixed yearly price for each unit, and come as long as it pays. The mean square of the error is then twice that price, unless it would be smaller without them. For visible errors we show, under stated conditions, why neither the number of investors nor the size of a gap need put an end to them. Our rule for the size of real errors could not be told from a much simpler one, a prediction on how fast large gaps close was refuted, and no result of ours has passed a test on published figures.

## What research has found

- *Prices are often quick.* For all but the smallest American shares, surprising news about earnings has been in the price on the day it came since about 2006 ([Martineau, 2022](https://doi.org/10.1561/104.00000122)).
- *Prices cannot contain everything if knowledge costs money.* Otherwise those who found out would not be paid (Grossman and Stiglitz, *American Economic Review*, 1980). How knowledge enters a price step by step is mostly studied in the model of Albert Kyle ([1985](https://doi.org/10.2307/1913210)).
- *Knowing may not be enough.* An error can grow before it shrinks, and those who correct it may have to sell too early ([De Long and others, 1990](https://doi.org/10.1086/261703)) or lose their clients just then ([Shleifer and Vishny, 1997](https://doi.org/10.1111/j.1540-6261.1997.tb03807.x)).
- *Every test of prices is a test of two things.* It also tests a model of the return that people require ([Fama, 1970](https://doi.org/10.1111/j.1540-6261.1970.tb00518.x)). So it is still in dispute whether the great swings of share prices are shared mistakes or changes in that return.
- *Returns that look fair prove little.* Let a price be typically 30 per cent off, and let half of an error be gone after some three years. The usual test would need just over 5,000 years of data for an even chance of noticing it ([Summers, 1986](https://doi.org/10.1111/j.1540-6261.1986.tb04519.x)).
- *That many people judge does not prove a price right.* Jack Treynor wrote that market efficiency is a premise and not a conclusion, since the mistakes of investors may be shared (*Financial Analysts Journal*, 1987).

Whether wrong prices do harm is disputed. Shares that funds had to sell in 2007 and 2008 stood far below others in the same industry, and in the two worst quarters those firms invested about 20 per cent less than their rivals ([Hau and Lai, 2013](https://doi.org/10.1016/j.jfineco.2012.11.001); we read a draft of 2011). Two later papers fault the usual way of measuring such sales. Much else speaks against the weight of the question. In American firms, knowing the share price adds little to what sales and earnings explain about investment (Morck, Shleifer and Vishny, *Brookings Papers on Economic Activity*, 1990). Much of the money only changes hands. We found no figure for the whole cost of wrong prices that does not come out of a model.

## What we bring

Most of our results are theorems in models, and no human referee has examined the proofs. A theorem does not say that a given real price is wrong. The numbers in the examples are invented. The parts of the frame are known, and putting them together is ours.

Each result stands first in words and then in symbols. The first three are about hidden errors, where the price is the best estimate that the public can make from the orders that it sees. The next three are about visible ones. The last point tells what failed.

### The market of the hidden errors in symbols

The value at the time $t$ is $\mu_t$, and the price $p_t$ is the value to be expected given the total of all orders so far, with nothing taken off for risk. The orders of people who know nothing special act as noise in that total. The error $V$ is the mean square of $\mu_t-p_t$, averaged over the life of the market, and $V_0$ is what it would be if nobody traded on information. A corrector hires the means to trade, called capacity, once and for good, before knowing whether they will be needed. A unit costs $k$ per unit of time. With $T$ units, trading at the pace $x$ costs $\frac{x^{2}}{2T}$ per unit of time, so twice the pace costs four times as much. Nobody minds risk, and nobody trades on news before it happens. The noise tells nothing about the value or about what anybody knows. The next three results have all this in common. They differ in what each corrector knows and in whether those who lose react.

### The error that pays for its own correction

Let very many small correctors know the value, and let anybody join them. The mean square of the error is then twice the cost of a unit of capacity. This equality of the short answer holds on average over the life of the market and for news of any kind. The same number is a lower limit for any number of traders and any strategies by which they cover their bills. For a single round of trade among people who fear risk, a factor of two of this kind was known ([Kyle, 1989](https://doi.org/10.2307/2297551); Verrecchia, *Econometrica*, 1982).

In symbols, if $V_0\gt 2k$, there is exactly one equilibrium, and in it

$$
V=2k
$$

If $V_0\le 2k$, nobody comes and the error is $V_0$. If an error of typically 9 per cent just pays the bill, then $2k=0.09^{2}$, and 9 per cent is what is left.

- *Conditions.* The news may follow any law, and $V_0$ is finite and not zero. The others do not see how much a corrector has hired. For the lower limit, $V\ge 2k$, neither who hires nor how much may be left to chance.
- *Where it fails.* With another contract, or another cost of trading, another error is left.
- *Where.* Section 1.8.2. The proof is Theorem B.2 in [*How wrong can a price be?, appendices*](../../proofs/from-the-works/how-wrong-can-a-price-be-appendices.pdf).

### Hard to beat and still wrong

Let each trader know only one of ten independent parts of a value, all of equal size, while news goes on and the means to trade must be paid for. In an example the price would be wrong by 30 per cent without trade. Each trader is ahead of it by only 1 per cent, and still it is wrong by 7.1 per cent relative to what they know together. Each guesses that what the others know tends to offset their own part, and holds back. That traders do so for this reason had been computed for a few large ones ([Foster and Viswanathan, 1996](https://doi.org/10.1111/j.1540-6261.1996.tb04075.x); [Bernhardt, Seiler and Taub, 2010](https://doi.org/10.1007/s00199-009-0456-y)).

In symbols, let there be $m\ge 2$ independent parts of equal size, and let $V_1$ be the mean square of the error with which a trader, who knows one part and the past orders, knows the whole value. If $2k\lt\frac{V_0}{m}$, there is exactly one steady equilibrium of the kind described under the conditions, and in it

$$
V=V_1+2k
$$

People come until their lead over the price, $2k$ in mean squares, just pays the bill. What none of them knows alone stays in the error. The theorem gives $V_1$ for every bill, by way of a helping number. For a small bill the error comes to

$$
V\sim\frac{3}{2^{4/3}}\left((m-1)\thinspace 2k\right)^{\frac{2}{3}}V_0^{\frac{1}{3}}
$$

where the sign $\sim$ says that the ratio of the two sides tends to one as $\frac{k}{V_0}$ tends to zero. With $m=10$, $2k=0.01^{2}$ and $V_0=0.3^{2}$ the exact law gives the 7.1 per cent, and this formula nearly the same. That the error goes with the power two thirds of such a cost is not ours: it is in print for other settings (Kyle and Obizhaeva, 2019, a draft, read in part).

- *Conditions.* This is for many small traders whose orders are in proportion to what they know, with equal means for each part. The news is normally distributed, keeps trickling in, as a Brownian motion does, and fades at one rate. The public sees the total of the orders and nothing else.
- *Where it fails.* If $2k\ge\frac{V_0}{m}$, nobody trades. If people who know all the parts may come as freely as the others, the error is $2k$ again.
- *Where.* Section 1.8.2. The proof is Theorem 4.1 in [*Hard to beat and still wrong*](../not-corrected/background/hard-to-beat-and-still-wrong.pdf).

### Correction that ends itself

Suppose that those who lose to the correctors choose once and for all how much to trade, and give up at a loss below what a perfectly right price would cost them. Better means of correction then help only up to a point. In an example anybody may hire the means to trade, and the losers give up at four fifths of the largest loss. As the means get cheaper the error falls to 18.1 per cent, and then it jumps to 30, as if nobody corrected. For one fact and one informed trader such a breakdown was known (Mendelson and Tunca, *Review of Financial Studies*, 2004; we read a working paper of 2000). We know of no real market that has been shown to stand beyond such a border.

In symbols, the correctors know the whole value again, and the noise is now the trading of the losers, who trade less the more they lose. Let them give up at the share $b$ of the largest loss, counted for each unit that they trade, with $0\lt b\lt 1$. The most accurate price that they can bear has the error

$$
V_b=(1-b^{2})\thinspace V_0
$$

If $V_b\lt 2k$, there is exactly one market with trade, and in it $V=2k$. If $V_b\ge 2k$, there is none, and

$$
V=V_0
$$

So when $2k$ falls through $V_b$, the error jumps from $V_b$ up to $V_0$. With $b=0.8$ and $V_0=0.3^{2}$ the root of $V_b$ is $0.6\cdot 0.3=0.18$. The 18.1 per cent of the example are the last step above this border.

- *Conditions.* The news is normally distributed, keeps trickling in, as a Brownian motion does, and fades at one rate, and $2k\lt V_0$. The correctors are many and small and do not think of what they do to the losers. Each hires one fixed amount, not by lot. The losers trade less and less as their expected loss grows, without a jump.
- *Where it fails.* Correctors who see what they do to the losers stop before the border. For news that comes in jumps a market can stay open beyond it. It is not shown that the market must be open above the border. For any given amount of capacity an empty market fits too, and that free entry rules this out we have not shown.
- *Where.* Section 1.8.2. The proof is Theorem 4.1 in [*When correction stops*](../not-corrected/background/when-correction-stops.pdf).

### Why visible errors can stay: the money behind them

Where correctors can take only a given amount, the average gap is at least what is left of the push behind the shared mistake after they have done their part, however many investors there are. That the share of the mistaken counts, and not their number, is already in the model of De Long and others (1990).

In symbols, let $v$ be the value that the public information gives, and $f$ the shared mistake about it. Person $i$ exposes the money $c_i$ and leans on the mistake to the degree $\beta_i$, which is below zero for somebody who bets against it. The money behind the mistake, less the money against it, is $B=\sum_i c_i\beta_i$. Correctors take up to $K$ of the mistaken demand, and each unit left over moves the price by $\lambda$. Then

$$
\mathbb{E}\lvert p_t-v\rvert\ge\lambda\thinspace\mathbb{E}\max(\lvert Bf\rvert-K,0)
$$

The number of investors is not in it. An example: 60 million lean on a story and 20 bet against it, so $B=40$, and the story is wrong by 20 per cent. That pushes with $0.2\cdot 40=8$ million. If correctors take 3, and each million left over moves the price by 1 per cent, the average gap is at least 5 per cent.

- *Conditions.* This is for demand in proportion to the mistake and a price that gives way evenly. The amounts $c_i$ and $K$ are given. People may also have mistakes of their own, which are zero on average whatever the shared one is, are not correlated with each other, and have a limited size.
- *Where.* Section 1.8.3. The proof is Theorem 5.2 in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### Why visible errors can stay: the bill while one waits

If a corrector has to pay the bills also while there is no gap, and decides before one opens, there is a highest bill that the work can bear. It depends on the speed at which gaps close, and not on their size. Where mistakes halve in about 3.5 years, the work is worth at most 3.7 per cent of one's wealth a year to one small corrector of ordinary caution who borrows freely, if nobody else corrects. How fast the wealth of such a person can grow was known ([Föllmer and Schachermayer, 2008](https://doi.org/10.1007/s11579-008-0009-3); Boguslavskaya and Boguslavsky, a working paper, 2003; both read in part). Ours is to read it as a highest bill.

In symbols, this corrector minds risk, with the relative risk aversion $\gamma\gt 1$, and pays the share $\chi$ of their wealth a year. The gap fades at the rate $\nu$ a year while chance keeps moving it. The work does not pay if

$$
\chi\ge\frac{\nu}{2(1+\sqrt{\gamma})}
$$

whatever the typical size of the gap, whatever the news about the value, and however long they can stay. Without news the limit cannot be lowered: every smaller bill is earned if the stay is long enough. With $\nu=0.2$, a half-life of 3.5 years, and $\gamma=3$ the limit is 0.037.

- *Conditions.* The gap has been moving for long and is normally distributed, and its shocks have nothing to do with the news. The bill runs all the time. The corrector decides before seeing the gap, leaves at a date that depends neither on the gap nor on the news, and pays no fees for trading.
- *Where it fails.* Whoever can come when a gap has opened, and leave again, is not bound by this.
- *Where.* Section 1.8.3. The proof is Theorem 4.1 in [*How long can a mistake last that everybody sees?*](../how-long/background/how-long-can-a-mistake-last.pdf).

### Why they need not show in returns

That the usual tests on returns have little chance against an error that fades slowly was shown by Lawrence Summers in 1986. We add to him a limit for every test that uses the returns of one thing alone. For a record of any given length and an error of any size there is a speed of fading so slow that, if nobody corrects the error, no such test finds it noticeably more often than it raises a false alarm. The nearest result that we know is about a general family of tests (Blough, 1992, *Journal of Applied Econometrics*, read in abstract).

In symbols, let the value that the public information gives move by independent steps with the variance $\sigma^{2}$. Let the error have the variance $S$, and let the share $\vartheta$ of it be left after each step, with $0\lt\vartheta\lt 1$. The returns then have the variance $R=\sigma^{2}+2(1-\vartheta)S$. Compare them with independent normal returns of the same variance, which show no pattern at all. A measure of how far $n$ returns of the two kinds can be told apart is the relative entropy $D$, and if $2(1-\vartheta)S\le\sigma^{2}$, then

$$
D\le n\left(\frac{S}{R}\right)^{2}\frac{(1-\vartheta)^{3}}{1+\vartheta}
$$

A test that raises a false alarm with the chance $\alpha$ finds the error with a chance of at most

$$
\alpha+\sqrt{\frac{D}{2}}
$$

As $\vartheta$ comes near to one, $D$ goes to zero for every $n$ and every $S$. An example: news moves the value by 4 per cent a month, and the error is typically 16 per cent and halves in about six years, so $\vartheta=0.99$. After fifty years of monthly returns, $n=600$, $D$ is at most 0.044, and no test with $\alpha=0.05$ finds it with a chance above 0.20. The best test finds it with a chance of 0.065, which is computed and not proved.

- *Conditions.* This is for normal and independent news and mistakes, which come in at the same strength all the time, and one rate of fading. All investors have equal weight, nobody corrects, and each unit of mistaken demand moves the price equally. The test sees the returns of one thing and nothing else, no payments and no accounts.
- *Where.* Section 1.8.3. The proof is Theorem 11.2 in [*A billion investors*](../going-wrong/background/a-billion-investors.pdf).

### What failed

We fixed a rule for the size of an error and held it against ten published cases, most of whose outcomes we knew. The seven of them that bear on visible errors were too few to tell it from a much simpler rule, and none tested it for hidden errors. We also predicted that large gaps shrink by the same number of points a year as small ones, if correctors come and go freely and have money enough. Published figures on closed-end funds refuted this.

## What is open

- One theory for both kinds of error. We have a part of one for hidden errors and separate answers for visible ones.
- Whether the correction of a visible error ends itself in any real market. In a model of ours it can ([Chapter 6](../not-corrected/README.md)), under stated conditions; above all, a sharp fall of the price must teach the crowd and a small one must not, which is assumed. Three laboratory studies speak against the use of this result: where it was made easier to bet against a price that was too high, the overpricing tended to end sooner, not later (Section 6.3.5). None of our cases is about people who buy because the price has risen.
- A forecast, from things measured before an error opened, of how large it will become and how long it will last.
- The measurements that a forecast would need: how alike the mistakes of investors are, weighted by money, how much money stands ready to correct, and what correctors pay. For no single error have we found all of them published before the price went wrong.

## What is in the chapter

| Part | What it tells |
|---|---|
| 1.1 The question | A price can be wrong for years while everybody can see it, or wrong in a way that nobody sees, although whoever knows better can earn by correcting it. |
| 1.2 What is a right price? | The definition: right relative to a stated set of information, with a discount for time and risk that is stated apart from the price. An example in numbers, the formula, Fama's efficient markets, and why a price that is hard to beat need not be right. |
| 1.3 How information gets into a price | People act on what they know because they earn by it. Why some error must remain if knowledge costs money, and why knowing may not be enough. |
| 1.4 Two ways of being wrong | Visible errors, against what is public, and hidden errors, against what some hold or could get at a cost. Four questions are put to both. |
| 1.5 Why it is hard to know | Every test of prices also tests a model of the return that people ask for. What the dispute over swings in prices settled, what returns can hide, and the few places where a sum decides. |
| 1.6 Why the question matters | What studies have found about firms, credit, working lives and savers, and what speaks against the importance of the question. |
| 1.7 The state of the field | Seven accounts: what each explains, what it leaves open, and which opening we work on. |
| 1.8 What we add, and what remains open | What we add in seven points, the last of them what failed, then the conditions, those who came near before us, and what remains open. |
| 1.9 The way through the chapters | What each chapter asks and what we contribute in it. |

The text is [introduction.pdf](introduction.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`.

## What changed last

Edition v53.81, 26 December 2026. The chapter now opens with the unifying thesis of the project and with three ways in which the textbook guarantee of right prices fails.

## Background texts

The proofs and further detail stand in older texts. The chapter names them at each result and lists them after the references.

| Part | Proofs and detail |
|---|---|
| Hidden errors (1.8.2) | [*How wrong can a price be?*, appendices](../../proofs/from-the-works/how-wrong-can-a-price-be-appendices.pdf), Appendix B.2; [*Hard to beat and still wrong*](../not-corrected/background/hard-to-beat-and-still-wrong.pdf), Sections 3 and 4; [*When correction stops*](../not-corrected/background/when-correction-stops.pdf), Theorems 3.1, 4.1 and 8.1 |
| Visible errors (1.8.3) | [*A billion investors*](../going-wrong/background/a-billion-investors.pdf), Proposition 2.1 and Theorems 5.2, 7.2, 7.3 and 11.2; [*How long can a mistake last?*](../how-long/background/how-long-can-a-mistake-last.pdf), Theorems 4.1, 6.1 and 7.1; [*When correctors end their own pay*](../not-corrected/background/when-correctors-end-their-own-pay.pdf), Theorems 3.3, 3.4, 3.6 and 4.6 |
| What remains open (1.8.4) | [*How wrong can a price be?*](background/how-wrong-can-a-price-be.pdf), Section 9.6; [*How long can a mistake last?*](../how-long/background/how-long-can-a-mistake-last.pdf), Section 11.1 |

Longer versions and extra detail are in `background/`. The first version of this chapter stays in [edition v51.1](https://github.com/sebthedoc/the-price-of-being-right/blob/v51.1/monograph/introduction/introduction.pdf). To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
