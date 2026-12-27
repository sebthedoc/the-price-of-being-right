# 5. How prices go wrong

Where do errors in prices come from?

Consensus in existing literature: *Partly settled.* Many causes of shared mistakes are well documented. How far they will carry a price cannot be told beforehand, as far as we have found. Ours: sums, in simple models, for the border between a push that dies out and one that grows.

Text: Written.

## The question

A put warrant is the right to sell a share at a fixed price before a fixed day. If the share costs far more than that price and the day is near, the right is worth next to nothing. Between 2005 and 2008 eighteen Chinese firms had such warrants in the market. Seventeen of the warrants became almost certain to expire worthless, for some weeks or months each. In those periods they were still traded, at 0.95 yuan on average ([Xiong and Yu, 2011](https://doi.org/10.1257/aer.101.6.2723)). At the end of May 2007 the tax on trading shares was raised, and warrants paid no such tax. When the market opened, their price rose by 58 per cent on average in one day (Pearson, Yang and Zhang; we read a draft of August 2016). The tax said nothing about what any warrant was worth.

A price is wrong, relative to some information, by its distance from what that information leads one to expect of the later payments, discounted for time and for risk. Here anybody could see the error, so we call it *visible*. An error is *hidden* if only some people can see it. The chapter asks how a price comes to leave its value, and what can be told beforehand: which way it goes, and how far.

## The short answer

One person who is wrong hardly moves a price. It goes wrong when something makes the mistakes of many people alike, or lets the view of a few count for much: a price that teaches, a story, few shares for sale, borrowed money, or somebody who pushes on purpose. It can also go wrong with no mistake that is shared, when people pay for the hope to sell on, or when somebody simply has to trade. The field speaks of *investor sentiment*, of *noise traders*, who trade on it as if it were news about value, and of a *bubble* when a price stands far above its value. Which way a price will be pushed can often be told beforehand. We have not found anybody who could say how far.

What we bring is four sums, by school algebra, in simple models. The first two are about people who buy because the price has risen. Let these followers add a fixed part of each rise to the price, and let others take back a small, fixed share of the gap between price and value each month. If the followers add less than the whole of each rise, a push dies out. If they add more, the swings grow without end. In a second sum we suppose that the followers multiply as the error grows, and then the size of the first push decides. Two more sums say which part of many mistakes stays in a price (the part that all share, in a large crowd in which nobody holds much of the money and nobody corrects), and when the most hopeful set the price (where few shares are for sale and doubters cannot sell short). The ideas behind these two were known. That borders like those of the first two sums exist was known before us as well, and we know of nobody who has shown on which side of them a real market stands.

## What research has found

- *Many people expect a rise to go on.* On a website where users ranked shares, those that had just risen were ranked higher, and shares ranked high returned less the following week ([Da, Huang and Jin, 2021](https://doi.org/10.1016/j.jfineco.2020.10.003)).
- *What catches the eye is bought more than sold.* It was so on the busiest days of a share in the accounts of 78,000 households at a large American broker ([Barber and Odean, 2008](https://doi.org/10.1093/rfs/hhm079)).
- *Those who sell forecast too much, and some buyers believe them.* Around sales of new shares, forecasts of long-run growth were too optimistic, most of all at the banks that led the sale ([Dechow, Hutton and Sloan, 2000](https://doi.org/10.1111/j.1911-3846.2000.tb00908.x); we read the abstract). Large traders discount the advice of such banks, and small ones follow it and lose ([Malmendier and Shanthikumar, 2007](https://doi.org/10.1016/j.jfineco.2007.02.001); we read a working paper of 2004).
- *One person's choice passes to another.* At a broker in Brazil, clients who were told of a friend's wish to buy an asset bought it in 71 cases of 100, against 42 when told nothing (Bursztyn and others, *Econometrica*, 2014; we read the accepted manuscript). What this does to a price has not been measured, as far as we found.
- *The hope to sell on can lift a price above every opinion of its worth.* This holds in models where people read the same news differently and nobody can sell short, that is, sell what they do not own ([Harrison and Kreps, 1978](https://doi.org/10.2307/1884166); [Scheinkman and Xiong, 2003](https://doi.org/10.1086/378531)). In symbols, if group $j$ will value the share at $v_j$ after the news, and people do not mind risk or waiting, have money enough, agree on the odds of the news and know how the others will read it, the price today is $\mathbb{E}\max_{j} v_j$, the average over the possible news of the highest of these values. This is never below the highest $\mathbb{E}v_j$, the most that any group thinks the share worth today.
- *Easier credit has lifted house prices.* Rules that eased lending in some places and not in others show it (Favara and Imbs, *American Economic Review*, 2015; Di Maggio and Kermani, *Review of Financial Studies*, 2017; we read drafts). How much of a whole boom credit made is not agreed.
- *A sharp rise is no proof of an error.* Whoever says that a price is wrong must also say what return people require, and that may have changed. Eugene Fama argues that the word bubble has no content unless a sharp rise reliably predicts a fall ([Fama, 2014](https://doi.org/10.1257/aer.104.6.1467)). In 40 cases an American industry had doubled in price in two years, in itself and over the market. The average return afterwards was not low. But a fall of 40 per cent within two years followed in 53 per cent of the cases, against about 14 per cent of any two years (Greenwood, Shleifer and You, *Journal of Financial Economics*, 2019).

## What we bring

These are sums in simple models, figures computed from published data, and our reading of sources. No human referee has examined them. The numbers in the sums are invented, and nothing in them is fitted to a market. The mathematics of the two borders and of the few shares is standard, and we do not present it as new. Each result stands first in words and then, where a formula says more, in symbols.

### The border of the followers

If followers add half of each rise again, a push of 10 per cent becomes 20. If they add 0.9 of it, the push becomes 100, as long as nobody pushes back. Now let others take back 3 per cent of the gap each month. The push of 10 then fades if followers add 0.5 or 0.9 of the last rise, and at 1.05 each swing is wider than the last. The border lies at 1, however small or large the share that is taken back, if it is more than nothing and at most the whole gap. That a steady price can lose its hold when followers become too eager was known ([Shiller, 1984](https://doi.org/10.2307/2534436); Brock and Hommes, *Journal of Economic Dynamics and Control*, 1998). Borders for markets of this kind go back to Beja and Goldman (1980), known to us from an account by others. There the border moves with the strength of those who push back, and here it does not.

In symbols, let $g_t$ be the error of the price after $t$ rounds, $b$ the part of the last rise that followers add, and $\kappa$ the share of the gap that others take back in a round:

$$
g_{t+1}=g_t+b(g_t-g_{t-1})-\kappa g_t
$$

At the start there is no error, and then a push: $g_0=0$ and $g_1=x$. If nobody pushes back, so that $\kappa=0$, and if $b\lt 1$, the error tends to

$$
\frac{x}{1-b}
$$

and if $b\ge 1$ it grows without limit. If $0\lt\kappa\le 1$, the error dies out when $b\lt 1$, swings for ever when $b=1$, and passes every limit when $b\gt 1$. So $\kappa$ does not enter the border. What moves it is money that answers to the rise itself. If some people sell $c$ times each rise, and $0\lt\kappa\le 1$, the error dies out exactly if

$$
-\left(1-\frac{\kappa}{2}\right)\lt b-c\lt 1
$$

so sellers who answer a rise too strongly make the price swing as well.

- *Conditions.* The push $x$ is not zero, and $b\ge 0$. There is one push and no other news. The followers answer the price mechanically and do not learn from losses.
- *Where.* Section 5.4.1. The proof is that of Theorem 10.1 in [*A billion investors*](background/a-billion-investors.pdf).

### The border of the push

Let followers add 0.5 of a rise at first, and 0.02 more for each per cent of error, with nobody pushing back and time running without steps. A push of 6 per cent then ends at 20, and one of 6.3 has no end. That the size of the first push can decide was known: [Bouchaud and Cont (1998)](https://doi.org/10.1007/s100510050582), which we read in part, have a feedback of the same form for crashes. There it works through the speed of the price, and here through the size of the error.

In symbols, let the part that followers add grow with the error $g$, from $b_0$ at the start:

$$
b(g)=b_0+\gamma g
$$

Let $w$ be the speed at which the error grows. The followers keep the movement up, but for the part that they do not add:

$$
\frac{dw}{dt}=-(1-b(g))\thinspace w
$$

The error starts at zero and the speed at $x$, which is the size of the push. The border is

$$
X=\frac{(1-b_0)^{2}}{2\gamma}
$$

If $x\le X$, the error rises towards

$$
\frac{(1-b_0)-\sqrt{(1-b_0)^{2}-2\gamma x}}{\gamma}
$$

and no further. If $x\gt X$, it passes every limit, and does so in finite time. With $b_0=0.5$ and $\gamma=0.02$ the border is a push of 6.25 per cent, and a push of 6 ends at 20.

- *Conditions.* $b_0\lt 1$, $\gamma\gt 0$ and $x\gt 0$. Nobody pushes back, and nothing limits how strongly people follow. That following grows with the error is an assumption. We looked for records of past bubbles that could test whether new people did most of the buying, and too few met our conditions. Around 2000 institutions, and not private persons, made most of the net purchases of American technology shares ([Griffin and others, 2011](https://doi.org/10.1111/j.1540-6261.2011.01663.x); we read a working paper).
- *Where it fails.* In steps of a month the border is elsewhere, at 5.7 in the example. That figure is computed and not proved.
- *Where.* Section 5.4.2. The proof is that of Theorem 10.2 in [*A billion investors*](background/a-billion-investors.pdf).

### Where a real market stands

We think that real markets cross such a border, and this is an opinion only. The figures for quiet times speak against it. Pieced together from published averages, followers add between 0.04 and 0.15 of a rise in rounds of a year, depending on how many follow, on the figures that fit our sum. This is computed and is no measurement, and it may be too low. In one laboratory it can be worked out for single people. It lay between about 0.4 and 1.2. In computer runs in which all follow by one rule, prices settle below 1 and go on swinging above it; the laboratory markets do not show this so plainly (the data: [Anufriev and Hommes, 2012](https://doi.org/10.1257/mic.4.4.35)). These figures stand for the $b$ of the first border. This is Section 5.4.3.

### Few shares for sale

Let opinions lie around the value with a normal spread of 30 per cent, each person's drawn on its own. Let doubters be unable to sell short, let each buyer take one share at most, and let buyers take their own view at face value. If there are shares for one person in twenty, the price is 49 per cent above the value, although no mistake is shared. The idea is that of [Miller (1977)](https://doi.org/10.1111/j.1540-6261.1977.tb03317.x), known to us through later work. The figures are ours.

In symbols, let $N$ people each have a view of what the share is worth, and let $F(z)$ be the chance that a view is at most $z$. There are $n$ shares, fewer than $N$. The price then lies between the view of the last who gets a share and that of the next, that is, between the $n$-th highest view and the one after it. If $N$ and $n$ grow, and the share $\frac{n}{N}$ tends to $q$ between 0 and 1, the price tends to

$$
F^{-1}(1-q)
$$

This is the view that only the share $q$ of the people exceed. Scheinkman and Xiong (2004) have a price of the same kind for views that are spread evenly. If the views are normally distributed around the value with the spread $s$, the price is too high by

$$
s\thinspace\Phi^{-1}(1-q)
$$

where $\Phi$ is the distribution function of the standard normal law. With $s$ of 30 per cent this is 25 per cent for $q=\frac{1}{5}$, 49 for $q=\frac{1}{20}$ and 77 for $q=\frac{1}{200}$.

- *Conditions.* The views are drawn independently from the same law, and $F$ is continuous and strictly increasing on an interval. Nobody can sell short, and nobody asks why it is they who end up with a share.
- *Where it fails.* A careful buyer would ask why all the others offered less, and would bid lower.
- *Where.* Section 5.5.2. The proof is that of Theorem 10.5 in [*A billion investors*](background/a-billion-investors.pdf).

### How alike people trade

From published records of random groups of clients we worked out how alike two persons' trades are. For the question when to buy, at one American broker from 1991 to 1996, the correlation comes out between 0.0002 and 0.002 (the trades: [Kumar and Lee, 2006](https://doi.org/10.1111/j.1540-6261.2006.01063.x)). For the question which share, it is from about 0.01 to 0.16 across brokers in the United States and Germany (the trades: [Barber, Odean and Zhu, 2009](https://doi.org/10.1016/j.finmar.2009.03.003); [Dorn, Huberman and Sengmueller, 2008](https://doi.org/10.1111/j.1540-6261.2008.01334.x)).

In symbols, let any two persons have the correlation $\rho$. If the averages of two separate random groups of $m$ persons have the correlation $r$, then

$$
\rho=\frac{r}{m(1-r)+r}
$$

For groups of 500 clients the published $r$, after the part that goes with the return of the market is taken out, is 0.147, which gives a $\rho$ of 0.00034. For groups of 5,000 it is 0.496, which gives 0.0002. So large groups move together although two persons hardly do. Few clients trade in a month, and trades differ in size. Allowing for both makes the $m$ that counts smaller, and raises $\rho$ to about 0.002. The figures for the question which share come from another measure, of herding, by another conversion.

Trades are not mistakes. If mistakes that come and go with the trades of such clients are no more alike than the trades, they alone would not make the price of a whole market absurd. About a mistake that people have held in common for years, or that all take up at once, the figures say nothing: then few trade, or nobody takes the other side. An earlier text of ours, up to edition v50, left out the condition that a mistake must show in the trades.

- *Conditions.* Every two persons are equally alike, and all vary equally much and count alike. The first does not quite fit the data: the $\rho$ that comes out falls as the groups grow. The step for sizes of trades supposes that they follow a lognormal law.
- *Where.* Section 5.3.1. The conversion is Lemma 12.1 in [*A billion investors*](background/a-billion-investors.pdf). The figures are computed and not proved.

### How alike professional forecasters err

For professional forecasters in the United States a part of the mistake can be measured, and there the likeness can be large: some 35 of them are worth no more than two to seven independent ones for interest rates, at the estimated bound, and up to about thirteen if one allows for chance. For growth we found none, and forecasters are not investors.

The difficulty is that all may be surprised by the same event, which is no mistake. But a part of their average error that could have been foretold from public data was no surprise. In symbols, let $S$ be the mean square of one forecaster's error, $A$ the mean product of the errors of two of them, $M$ the mean square of the error of the average forecast, and $Q$ the mean square of the part of that error which public data foretell. Then at most $M-Q$ is surprise, and the correlation $\rho$ of two forecasters' mistakes is at least

$$
\frac{A-(M-Q)}{S-(M-Q)}
$$

A group of $h$ equally good forecasters is worth as much as this number of independent ones:

$$
\frac{1}{\frac{1-\rho}{h}+\rho}
$$

With 34 forecasters and $\rho=0.5$, the lower bound for the interest rate at three months, three quarters ahead, that is 1.9, so the group is worth at most this many.

- *Conditions.* $A$ and $M-Q$ are both smaller than $S$. The surprise has nothing to do with public data or with the forecasters' mistakes. The foretelling is linear, and it uses the whole record, which nobody had at the time.
- *Where it fails.* The years 2020 and 2021 are left out. With them the bounds for unemployment a few quarters ahead are much weaker.
- *Where.* Section 5.3.2. The bound is Proposition 12.4 in [*A billion investors*](background/a-billion-investors.pdf). The figures are computed and not proved.

### Five conditions beside five famous cases

A table asks of Palm, Chinese A shares, the warrants, Royal Dutch and Shell, and Shanghai in 2015 whether people were alike, whether the price taught them, whether they bought to sell on, whether few shares were for sale, and whether the value was hard to check. Most cells are open or thin, and famous cases cannot show which cause is usual. This is Section 5.9.1.

### More than one equilibrium among a few large traders

Traders who share risk may report other beliefs than their own, and so move the price. Anthropelos and Kardaras (2017) left open whether such a game has only one equilibrium with three traders or more. With three it has exactly one; with four of equal risk tolerance too. For every number from four on there are tolerances and beliefs with several, and equal tolerances do not rule this out for five or more traders and enough states. Not every part is checked by machine to the end; the section says which.

- *Where.* Section 5.8. The Lean files are in the [companion repository](https://github.com/sebthedoc/risk-sharing-nonuniqueness), version 1.3.0 ([doi:10.5281/zenodo.25686140](https://doi.org/10.5281/zenodo.25686140)). The later cases with equal tolerances are not in that version; their Lean file is [AKEqualAll.lean](../../proofs/open-problems-solved/ak-4agent-disproof/AKEqualAll.lean). That some open set of beliefs has at least three equilibria is proved [on paper only](../../proofs/open-problems-solved/ak-4agent-disproof/THREE_EQUILIBRIA.md).

## What the evidence says

None of our four results was put to a full test. Letting doubters sell short did not lower prices in two good tests. In one, two of three counts could not have seen a fall as small as we expect, and the third excludes any fall. The other excludes a large fall, but not one of a few per cent. In one laboratory prices were further off than the people who made them. On the other side, people do trade alike, and more shares for sale lowered prices in China. Our border for people who follow the price could not be tested, because the measures of how strongly people follow do not hold.

| Result | What published studies say |
|---|---|
| Private mistakes cancel in a large crowd, a shared one stays | *Mixed.* People do trade alike, in large groups too. But in one laboratory prices were further off than the people who made them, and markets of equals priced better than mixed ones. Nobody has varied the number of traders and measured their mistakes. |
| The border of the followers | *Mixed.* The algebra stands, but no study tests it. The strength of following has been measured only on the prices that ran or settled, once with a ceiling that spoiled the measure. A strong pull ended large bubbles, which we do not say. |
| The size of the first push can decide, and the top needs no news | *Mixed.* That the size of the push decides is untested. Our remark that nothing seen from outside tells the markets apart does badly: how steeply a price has risen says something about whether it will crash. It can hold at most before the push. |
| Few shares for sale, and doubters who cannot sell | *Mixed.* When doubters were let in to sell short, by a rule or by lot, prices did not fall. For us speaks China, where many more shares for sale lowered prices, most where trading was heavy. Shares were hardly ever shown to be scarce. |

Studies so far: speaks against 7, mixed 8, cannot tell 28, in line with it 6. A study that bears on two results is counted twice. What we expected was written down before the search, on 25 December 2026, 16:53:27 UTC. All studies and reasons are on the page [Held against published studies](../EVIDENCE.md).

## What is open

- Whether mistakes are alike, weighted by money, before, during and after one boom. Nobody has measured it in the works that we could read.
- On which side of the border of the followers a real market stands.
- How large a push must be to cross the second border.
- How fast a story spreads, measured apart from the price, and what it does to the orders and to the price.
- How far a price will go. For the size of one large error we found no forecast made from things measured before it.

## What is in the chapter

| Part | What it tells |
|---|---|
| 5.1 Where do errors come from? | The warrants of 2007, three answers of the field, and what can be told beforehand about direction and size. |
| 5.2 How people err together | Following the last move, what catches the eye, being too sure, listening to the seller, what one has lived through, and what decides the direction. |
| 5.3 How alike people are | Trades of private investors, errors of professional forecasters, answers of machines, and how likeness could be measured. |
| 5.4 The price as teacher | The two borders, whether a real market crosses them, who follows, and whether people become alike while a price rises. |
| 5.5 No shared mistake needed | Buying in order to sell, few shares for sale, and orders that move a price. |
| 5.6 Stories | How a choice passes from one person to another, what lies between that and a price, and when following others is reasonable. |
| 5.7 Borrowed money | How lending can lift a price, what has been seen, and what speaks against credit as the cause. |
| 5.8 Pushed on purpose | Buying, praising and selling, misstated accounts, how much of it is seen, and whether a game among a few large traders has only one equilibrium. |
| 5.9 Side by side | Five conditions against five cases, which sharp rises ended badly, and whether the cause of a boom can be read from its shape. |
| 5.10 What the evidence says about our results | Published studies held against four results of the chapter: none was put to a full test and the signs are mixed. Letting doubters sell short did not lower prices in two good tests, and the border for people who follow the price has not been tested. |
| 5.11 What is open | Three questions, and what the chapter comes to. |

The text is [how-prices-go-wrong.pdf](how-prices-go-wrong.pdf). Its source is `chapter.tex` with the parts in `sections/`, and its literature is in `sources.bib`.

## What changed last

Edition v53.92, 27 December 2026. Section 5.8 now says that with equal risk tolerances, in the cases where there can be two equilibria by the examples that Lean checked, an open set of beliefs has at least three. This is proved on paper only, not checked by machine.

## Background texts

The proofs and further detail stand in these older texts.

| Part | Read |
|---|---|
| The question, and the ways in short | [*Absurd prices*](background/absurd-prices.pdf), Section 1; [*How investors err*](background/how-investors-err.pdf), Section 1; [*How wrong can a price be?*](../introduction/background/how-wrong-can-a-price-be.pdf), Sections 1.4, 3 |
| Mistakes that people share: what others found | [*How investors err*](background/how-investors-err.pdf), Sections 3.1 and 3.2, 3.4, 4.1 and 4.2, 4.4, 5.1 to 5.3, 6.1, 6.4, 7.1 and 7.2 |
| How alike people are: our measurements from published data | [*How wrong can a price be?, appendices*](../../proofs/from-the-works/how-wrong-can-a-price-be-appendices.pdf), Appendix A.2; [*A billion investors*](background/a-billion-investors.pdf), Sections 10.1, 12.1 and 12.2, 12.5 and 12.6 |
| The price as teacher, and buying in order to sell | [*Absurd prices*](background/absurd-prices.pdf), Section 2; [*A billion investors*](background/a-billion-investors.pdf), Sections 10.2 to 10.5 |
| Stories and imitation | [*How a story moves a price*](background/how-a-story-moves-a-price.pdf), Sections 1, 2.1 to 2.3, 3, 4.1 to 4.3, 5.1, 6.1, 7.1 to 7.4, 8, 10.1 and 10.2 |
| Trading itself moves the price | [*What trading does to a price*](background/what-trading-does-to-a-price.pdf), Sections 1, 2.1 and 2.2, 2.5, 5.3, 6.1 to 6.3; [*A billion investors*](background/a-billion-investors.pdf), Section 10.7; [*Prices that move without a reason*](../fast-moves/background/prices-that-move-without-a-reason.pdf), Section 2.3 |
| Borrowed money | [*Markets side by side*](../markets/background/markets-side-by-side.pdf), Section 4 |
| Prices pushed on purpose | [*Markets side by side*](../markets/background/markets-side-by-side.pdf), Section 5 |
| Can the cause be read from the shape? | [*Which shapes can a wrong price have in time?*](background/which-shapes.pdf) (new in v53.13; goes with [*What do loans add to a wrong price?*](../markets/background/what-do-loans-add.pdf) beside Chapter 13) |
| Which sharp rises end badly, and the causes side by side | [*Absurd prices*](background/absurd-prices.pdf), Section 3.1; [*A billion investors*](background/a-billion-investors.pdf), Section 10.9 |

Longer versions and extra detail are in `background/`. To correct or extend this chapter, see [how to take part](../../CONTRIBUTING.md).
