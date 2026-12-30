# Two bidders: an auction with all four properties exists

The question is Remark 1 of Komal Malik and Debasis Mishra, Pareto Efficient Combinatorial Auctions: Dichotomous Preferences Without Quasilinearity, Journal of Economic Theory 191, 2021 (page 26 of arXiv:2009.12114v1). The remark asks about two and three agents with more than two objects. This text is about two agents, for every number of objects from two up. For three agents only some cases are settled; they are in the last section. The Lean file is [TwoAgents.lean](TwoAgents.lean), and this text gives the same proof in words.

## The setting

$M$ is a finite set of $m\ge2$ objects. An agent gets a bundle $A\subseteq M$ and pays $t$. A preference is *classical* if less payment is better, more objects are not worse, it is continuous in the payment, and every difference between bundles can be made up by money. The *willingness to pay* for $A$ at $t$ is the $x$ for which $(A,t+x)$ is as good as $(\emptyset,t)$.

*Quasilinear dichotomous preferences.* There are a family $S$ of acceptable bundles and a value $w\gt0$. The utility is $v(A)-t$ with $v(A)=w$ for $A\in S$ and $v(A)=0$ otherwise. The empty bundle is not in $S$, $S$ is not empty, and a bundle that contains an acceptable one is acceptable. So $M\in S$.

*Desirable.* A mechanism takes the reported preferences and gives disjoint bundles and payments. It is desirable if

- no agent gains by a false report, whatever the other reports,
- it is Pareto efficient: no other disjoint bundles and payments leave each agent at least as well off and the revenue at least as high, with one of these strictly better,
- each agent is at least as well off as with $(\emptyset,0)$,
- no payment is negative.

## The preference $R_0$

Fix an object $o$ and let $k(t)=\frac{3t-\sqrt{t^2+2}}{2}$. The utility of $R_0$ is

$$
u(A,t)=-k(t)\text{ if }o\in A,\qquad u(A,t)=-t\text{ if }o\notin A\ne\emptyset,\qquad u(\emptyset,t)=-t-1.
$$

*Facts on* $k$. The root $\sqrt{t^2+2}$ is larger than $|t|$ and its slope lies strictly between $-1$ and $1$. So

- $k(t')-k(t)\gt t'-t$ for $t'\gt t$, and $k$ takes every real value once,
- $k(t)\lt t$,
- $k\left(\frac{1}{2}\right)=0$.

Let $V$ be the number with $k(V)=1$. It is $V=\frac{3+\sqrt{5}}{4}\approx1.309$. Since $k(1)\lt1$, $V\gt1$.

*Classical.* The utility falls strictly and continuously in $t$ and takes all real values. Since $-k(t)\gt-t\gt-t-1$, a larger bundle is never worse.

*Heterogeneous demand.* At payment $0$ the willingness to pay is $V$ for a bundle with $o$ and $1$ for any other bundle that is not empty. These differ.

*Strict decreasing marginal willingness to pay.* For two different objects, together they are worth $V$ if one of them is $o$, and $V\lt V+1$. Otherwise they are worth $1\lt2$.

*Strict positive income effect.* Let $(\lbrace b\rbrace,t')$ be as good as $(\lbrace a\rbrace,t)$ with $t'\gt t$. This is possible only if $b=o$ and $a\ne o$, and then $k(t')=t$. For $\delta\gt0$ we get $k(t'-\delta)\lt k(t')-\delta=t-\delta$. So $(\lbrace b\rbrace,t'-\delta)$ is strictly better than $(\lbrace a\rbrace,t-\delta)$.

## The prices

Each agent faces a price for every bundle $A$ that depends only on the other agent's preference:

- *The other is* $R_0$: the price is $0$ if $o\notin A$, it is $V$ if $A=M$, and it is $\frac{1}{2}$ for all other $A$.
- *The other is dichotomous with* $S$ *and* $w$: the price is $0$ if $M\setminus A\in S$, and $w$ if not. This is $w-v(M\setminus A)$.

In both cases it is the most that the other agent would pay to add $A$ when it already has $M\setminus A$ for nothing. For $R_0$ this holds because $k\left(\frac{1}{2}\right)=0$ and $k(V)=1$. The price of $\emptyset$ is $0$ and no price is negative.

*Claim.* For every pair of preferences there are disjoint bundles $A_1$ and $A_2$ with two properties:

1. Each agent likes its bundle at its price at least as well as any other bundle at its price.
2. If disjoint $B_1,B_2$ and payments $s_1,s_2$ leave both agents at least as well off, then $s_1+s_2$ is at most the revenue.

*The claim gives the theorem.* The mechanism assigns these bundles at these prices. The own report does not change the own prices, so by (1) no false report helps. The empty bundle costs $0$, so by (1) nobody loses by taking part. No price is negative. For efficiency, suppose that other bundles and payments leave both agents at least as well off and bring at least the same revenue, with something strictly better. If the revenue is higher, this contradicts (2). If an agent is strictly better off, its payment can be raised a little by continuity and it is still at least as well off. Then the revenue is higher, against (2).

## The claim, case by case

### Two dichotomous agents

Let $A_1$ maximize $v_1(A)+v_2(M\setminus A)$ and put $A_2=M\setminus A_1$. Agent 1 gets $v_1(A)+v_2(M\setminus A)-w_2$ from the bundle $A$ at its price, so $A_1$ is best. The same holds for agent 2. For (2): the payments $s_1+s_2$ are at most $v_1(B_1)+v_2(B_2)$ less the two utilities. As $B_2\subseteq M\setminus B_1$, the sum $v_1(B_1)+v_2(B_2)$ is at most $v_1(A_1)+v_2(A_2)$, which gives the revenue.

### Two agents with $R_0$

Let $A_1=\lbrace o\rbrace$ at the price $\frac{1}{2}$ and $A_2=M\setminus\lbrace o\rbrace$ at $0$. (If $m=2$, this is the other object.) Both agents have the utility $0$, since $k\left(\frac{1}{2}\right)=0$. The bundles $M$ and $\emptyset$ give $-1$, so $0$ is the best possible. For (2): with a utility of at least $0$ an agent pays at most $\frac{1}{2}$ if it has $o$, and at most $0$ if not. Only one has $o$, so the revenue is at most $\frac{1}{2}$.

### One agent with $R_0$ and one dichotomous agent

Call them the $R_0$ agent and the $S$ agent. Take the first of these cases that applies.

*(a) Some* $A\in S$ *does not contain* $o$. The $S$ agent gets $A$ at $0$, and the $R_0$ agent gets $M\setminus A$, also at $0$. The $S$ agent has the utility $w$, the most possible. The $R_0$ agent has $o$ for nothing, and no price is negative, so this is best. For (2): the $S$ agent pays at most $0$ if it is to keep the utility $w$. The $R_0$ agent pays at most $0$ if it has $o$. Without $o$ it would have to be paid, because $-k(0)\gt0$. The revenue is at most $0$.

*(b) Every acceptable bundle contains* $o$, *and some* $A\in S$ *is not* $M$. For the $R_0$ agent every bundle with $o$ costs $w$, because what is left lacks $o$ and is not acceptable. The bundle $M\setminus A$ costs $0$. For the $S$ agent every acceptable bundle costs $\frac{1}{2}$ or $V$.

- If $w\ge\frac{1}{2}$, the $S$ agent gets $A$ at $\frac{1}{2}$ and the $R_0$ agent $M\setminus A$ at $0$. The utilities are $w-\frac{1}{2}\ge0$ and $0$. Both are best, since $-k(w)\le0$. For (2): if the $S$ agent gets an acceptable bundle, it pays at most $\frac{1}{2}$, and the $R_0$ agent is without $o$ and pays at most $0$. If not, the $S$ agent pays at most $\frac{1}{2}-w\le0$ and the $R_0$ agent at most $\frac{1}{2}$. The revenue is at most $\frac{1}{2}$.
- If $w\lt\frac{1}{2}$, the $R_0$ agent gets $M$ at $w$ and the other nothing. The $R_0$ agent has $-k(w)\gt0$, more than any bundle without $o$ gives. The $S$ agent would have to pay more than $w$ for an acceptable bundle. For (2): if the $R_0$ agent has $o$, it pays at most $w$, and the $S$ agent has nothing acceptable and pays at most $0$. If the $R_0$ agent does not have $o$, it pays at most $k(w)\lt0$, and the other at most $w$. The revenue is at most $w$.

*(c) Only* $M$ *is acceptable.* For the $R_0$ agent every bundle but $\emptyset$ costs $w$.

- If $w\ge V$, the $S$ agent gets $M$ at $V$ and the other nothing. The $S$ agent has $w-V\ge0$. The $R_0$ agent has $-1$, and any bundle at the price $w$ gives at most $-k(w)\le-1$. For (2): if the $S$ agent gets $M$, it pays at most $V$, and the $R_0$ agent has nothing and pays at most $0$. If not, the $S$ agent pays at most $V-w\le0$, and the $R_0$ agent at most $V$. The revenue is at most $V$.
- If $w\lt V$, the $R_0$ agent gets $M$ at $w$ and the other nothing. The $R_0$ agent has $-k(w)\gt-1$, and $-k(w)\gt-w$, so this is best. The $S$ agent would pay $V\gt w$ for $M$. For (2): if the $S$ agent gets $M$, it pays at most $w$, and the $R_0$ agent has nothing and pays at most $k(w)-1\lt0$. If not, the $S$ agent pays at most $0$, and the $R_0$ agent at most $w$. The revenue is at most $w$. $\blacksquare$

## What was known

The idea of asking each of two agents a price taken from the other's demand is known for identical units: Shinozaki, Kazumura and Serizawa, ISER Discussion Paper 1097, 2020, Propositions 4 and 5. Their domain has no dichotomous preferences and no different objects.

The proof uses the two agents in an essential way: with three, the price for one depends on how the other two would share the remaining objects.

## Three bidders, three or more objects

This is a partial result, written and checked by AI systems; no human referee has examined it. It does not settle the authors' conjecture for three bidders.

Notation. M is the set of objects, |M| >= 3. A classical preference R0 is written u(X,t): utility of bundle X at
payment t, strictly decreasing and onto in t, weakly increasing in X, u(empty,t) = -t. WP(X) is the willingness
to pay for X at payment zero, that is, the payment with u(X,WP(X)) = 0. An object a is a good if WP(a) > 0.
A "(B,v) bidder" is quasilinear dichotomous: value v > 0 for any bundle containing B. All theorems use only
single-minded (B,v) bidders next to R0, a smaller domain than the article's, which makes the impossibility
stronger. Machine-checked statements: ThreeBidders.lean.

### Facts used
1. Among three (B,v) bidders a desirable mechanism allocates to maximise the sum of values (Pareto
   efficiency with transfers), a loser pays 0 and a winner at most the value.
2. (Price floor) Bidder i reports R0 and gets (X,t). If a (X',v) bidder in that seat, X' in X, loses for every
   v < L, then t >= L, or by reporting R0 it would gain.
3. (Menu) If a (B,v) bidder in that seat wins for every v > L, then R0 likes (X,t) at least as much as (B,L).

### Theorem A'
Three bidders, |M| >= 3. Suppose R0 has objects a, c with 0 < WP(a) < WP(c) = WP(M), and strict positive income
effect between a and c: if t < t', u(c,t') = u(a,t) and d > 0, then u(a,t-d) < u(c,t'-d). Then no desirable
mechanism exists on any domain containing DQL and R0. (Lean: `no_desirable_wp`, and the slightly more general
`no_desirable_of_zero_level`.)

Proof. Let g = WP(c), w_a = WP(a), alpha = u(a,0) > 0. Apply the income effect with t = w_a, t' = g, d = w_a:
alpha = u(a,0) < u(c,g-w_a). Since g > w_a, also u(c,g-w_a) < u(c,0). So u(c,0) > alpha, and the q with
u(c,q) = alpha satisfies q > 0; q < g because u(c,g) = 0 < alpha; and g - w_a < q, that is, g - q < w_a.
Choose g - q < w' < w < min(w_a,g). Let K = M \ {a} and Y = M \ {c}; they share a third object.

(A) Reports (R0, (K,g), (a,w)). By fact 3, R0 likes its outcome (X,t) at least as much as (a,w), level
u(a,w) > u(a,w_a) = 0. If X meets K then t >= g (fact 2), so its level is at most u(M,g) = 0. An empty X with
t >= 0 has level at most 0. Hence X = {a}: bidder 3 does not get a, gets utility 0 and pays 0.

(B) Reports (R0, (K,g), (Y,w')). By fact 3 (with B = {c}, L = g - w') R0's level is at least u(c,g-w') > alpha.
If X is not within {c}: X within {a} gives level at most alpha; otherwise t >= g (fact 2) and the level is at
most u(M,g) = 0. So X is within {c}, and it is not empty, so X = {c}. Then (K,g) cannot be served. If bidder 3
were not served, giving it Y for w' would be a Pareto improvement. So bidder 3 gets Y, which contains a, and
pays at most w'.

The (a,w) bidder of (A) therefore gains by reporting (Y,w'): utility at least w - w' > 0 instead of 0. QED

### Corollary: every unit-demand preference with different objects
The article (Section 3.3) asks a unit-demand preference to satisfy WP(S,t) = max over a in S of WP({a},t) for t
in R+. At t = 0 this gives WP(M) = max over a of WP(a). Let every object be a good, let the objects not all have
the same WP, and let there be strict positive income effect between any two objects. Take c with the largest WP
and a with a smaller one. Then 0 < WP(a) < WP(c) = WP(M), so Theorem A' applies. Nothing is assumed about unit
demand at other utility levels. Theorem A' also covers many preferences that are not unit demand.
The preference of the public two-bidder proof (entry 183) is an instance.

The Lean file also keeps two weaker special cases, `no_desirable_of_enough` and `no_desirable_unit_demand`. The
latter assumes u(X,t) = max over x in X of u(x,t) at every t, which is more than the article's unit demand asks.

### Theorem B (every R0 meeting the article's conditions)
Let |M| >= 3 and let a, b be two objects, both goods, with WP({a,b}) < WP(a) + WP(b). The article's conditions
(objects are goods, strict decreasing marginal WP) give this. Let alpha = u(a,0), beta = u(b,0), let e_a solve
u(ab,e_a) = beta and e_b solve u(ab,e_b) = alpha. If a desirable mechanism exists for three bidders, then
u(a,e_a) = u(b,e_b). No income effect is needed. (Lean: `necessary_balance`.)

Proof. Let Z = M \ {a,b}, nonempty, and let bidder 3 be (Z,V) with V huge.
0. If the other two report R0 or (Y,v) with Y in {a,b}, bidder 3 gets Z: otherwise hand Z to it for V and keep
   the others indifferent on their objects within {a,b}; they need at most a bounded total compensation < V.
1. Reports ((Y,v), R0, (Z,V)) with Y = a, b or ab, and e = e_a, e_b, WP(ab). The R0 bidder's outcome is bounded
   by the all-dichotomous profiles (facts 2, 3). One gets: the first bidder is served if v > e and not if v < e.
2. Reports (R0, R0, (Z,V)). By 1 and facts 2, 3, each R0 bidder likes its outcome at least as much as (a,e_a),
   (b,e_b), (ab,WP(ab)), and pays at least e_Y if it holds Y. If one holds nothing, or one holds both, splitting
   a to one and b to the other at prices keeping both indifferent raises revenue. So one holds a and the other b.
   Their payments are then exactly e_a and e_b, and each weakly prefers its own to the other's. QED
