# Mixed and correlated equilibria bring nothing new when one middle price fits

Question: Onger and Foscari, Equilibria and Learning in Competitive Market Making, arXiv 2610.30891, version 1, page 11. This is a part of an answer. The file `Main.lean` proves it.

## Setting
$V$ has a distribution on $[0,1]$ without atoms, with the mean $\mu$, the lowest value $v$ and the highest value $w$ of its support. There are $N\ge2$ makers with quotes $0\le b_i\le a_i\le1$. $X$ is the lowest ask and $Y$ the highest bid. With the midpoint $m=\frac{x+y}{2}$ put

$$A(x,y)=E[(x-V)1(V\gt m)],\qquad B(x,y)=E[(V-y)1(V\lt m)].$$

These are the profits of the ask side and of the bid side. Makers with the same best quote share them equally. A correlated equilibrium is a distribution of quotes, one pair for each maker, such that no maker gains by a rule that replaces the own recommended quotes by others. Mixed equilibria are correlated equilibria.

Let $a(m)=E[V|V\gt m]$, $b(m)=E[V|V\lt m]$ and $H(m)=\frac{a(m)+b(m)}{2}$. A fixed point is an $m$ with $v\lt m\lt w$ and $H(m)=m$.

## Theorem
In every correlated equilibrium there are fixed points $m_1$ and $m_2$ with $a(m_1)\le X\le a(m_2)$ and $b(m_1)\le Y\le b(m_2)$ almost surely. If there is only one fixed point $m$, then almost surely $X=a(m)$ and $Y=b(m)$, and at least two makers post each of them.

## Facts about the profits
For $y\le x$, $A$ falls when $y$ rises, and $B$ rises when $x$ rises: the trades that are lost or added have values between the quotes. Both are continuous. Let $\Pi=A+B$. Then $\Pi(x,y)=\frac{x-y}{2}-E|V-m|$. So for $y\le c$

$$\Pi(x,y)-\Pi(x,c)\le(c-y)P\left(V\le\frac{x+c}{2}\right).\qquad(1)$$

Also $\Pi(x,y)$ is the least value over all $t$ of $E[(x-V)1(V\gt t)+(V-y)1(V\lt t)]$.

The map $V\to1-V$ exchanges the two sides. So each step below has a mirror image.

## Step 1: a quote cannot lose on average
Let $W$ be a set of recommendations to maker $i$. If the maker asks $1$ instead of $a_i$ on $W$, the profit from the ask is given up, and the profit from the bid does not fall. (If the maker has the best ask and the best quotes are crossed, the maker does not have the best bid.) So in equilibrium the mean profit of maker $i$ from the ask on $W$ is at least $0$. The same holds for the bid.

## Step 2: $Y\le\mu\le X$
An ask $x\lt\mu$ has $A(x,y)\le0$, as $x\lt\mu\le a(m)$. By step 1 such asks earn $0$ almost surely. If $X\lt\mu$ and $A(X,Y)=0$, then $V\gt m$ never happens, so $m\ge w$ and $Y\gt\mu$. The best bidder then loses $Y-\mu$, against step 1. The other half is the mirror image.

## Step 3: $Y\ge v$
Let $c\lt v$. Let each maker, alone, use the rule: if the recommended bid is below $c$, bid $c$. The gains of all makers add up to at most $0$. Where $Y\lt c$ the sum is

$$(N-1)B(X,c)-(\Pi(X,Y)-\Pi(X,c)),$$

and elsewhere it is not negative. Let $p=P(V\le\frac{X+c}{2})$. We have $B(X,c)\ge(v-c)p$. Let $T$ be the set of all $c\lt v$ such that almost surely $Y\lt c$ implies $p=0$. If $c$ is in $T$, all smaller numbers are. Suppose $\sup T=s\lt v$. Take a small $\delta$, $c=s+\delta$ and $c'$ in $T$ with $c'\gt s-\delta$. Where $Y\lt c'$, nobody sells at the bid $Y$ or $c'$, so $\Pi(X,Y)=\Pi(X,c')$. With (1) the loss is at most $2\delta p$ wherever $Y\lt c$. For small $\delta$ this is less than $(v-c)p$, so $p=0$ almost surely there, and $c$ is in $T$. This contradicts $c\gt s$. So every $c\lt v$ is in $T$. As $X\ge\mu\gt v$, we have $p\gt0$ for $c$ close to $v$. So $Y\ge v$.

## Step 4: the lowest quotes
Let $x$ and $y$ be the essential lower bounds of $X$ and $Y$. Then

$$A(x,y)\ge0\ge B(x,y).$$

If $A(x,y)\lt0$, then asks close to $x$ lose, since $A$ falls in $y$ and $Y\ge y$. This contradicts step 1. If $B(x,y)\gt0$, then $y\lt\mu$. Use the rule of step 3 with $c$ slightly above $y$. Where $Y\lt c$ the sum of the gains is at least $(N-1)\frac{B(x,y)}{2}-(c-y)\gt0$, elsewhere it is not negative, and $Y\lt c$ has a positive chance. This is a contradiction.

## Step 5: a fixed point below
Let $m_0=\frac{x+y}{2}$. As $x\ge\mu$ and $y\ge v$, we have $m_0\ge\frac{\mu+v}{2}\gt v$. Put $a(m)=w$ for $m\ge w$. Step 4 gives $x\ge a(m_0)$ and $y\ge b(m_0)$, so $H(m_0)\le m_0$. (If $m_0\ge w$, use $x\ge2w-\mu\gt w$.) $H$ is monotone, and $H(m)\ge\frac{\mu+v}{2}$ for $m\ge\frac{\mu+v}{2}$. So $H$ maps the interval from $\frac{\mu+v}{2}$ to $m_0$ into itself, and by the theorem of Tarski it has a fixed point $m_1\le m_0$ there. It is below $w$, because $b(m)\le\mu\lt w$. Then $x\ge a(m_1)$ and $y\ge b(m_1)$. The mirror image gives $m_2$. With one fixed point, $X=a(m)$ and $Y=b(m)$ almost surely.

## Step 6: two makers at each best quote
Now $A=B=0$ almost surely, and nobody earns anything. Write $x=a(m)$ and $y=b(m)$. Suppose that maker $i$ is alone at the ask $x$ with a positive chance. Let the maker use the rule: if the recommended ask is $x$, quote the bid $y+\varepsilon^2$ and the ask $x+\varepsilon$. Choose $\varepsilon$ so that the lowest ask of the others is $x+\varepsilon$ with chance zero.

If all others ask more than $x+\varepsilon$, the maker is alone on both sides. By the least-value property the profit is at least

$$\varepsilon P\left(V\gt m+\frac{\varepsilon+\varepsilon^2}{2}\right)-\varepsilon^2.$$

Otherwise the maker has only the bid side and loses at most $\varepsilon^2$. For small $\varepsilon$ the first case has a chance that stays above a positive number. So the rule gains, a contradiction. The bid side is the mirror image. $\blacksquare$

## What stays open
If $H$ has several fixed points, only the first part of the theorem holds. Whether an equilibrium can then have best quotes that are not of the form $a(m)$, $b(m)$ is not decided here.

## Other equilibria

When several middle prices fit there can be other mixed equilibria, also with a density positive on the whole interval from 0 to 1. The example and its proof are in [Main.lean](Main.lean), theorem `OF.other_equilibrium_full_support`; they are not written out here.
