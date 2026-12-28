# The lower bound on the revenue of a first-price auction is not reached, but it can be exact

Question of Zhang, Coarse Revenue Guarantee in First Price Auction and Beyond, arXiv 2610.24901, version 1, Section 7, page 25, and page 30. The file `TwoBuyers.lean` proves parts 1 and 2 for two buyers and uniform values.

## Setting
Two buyers have values $v_1,v_2$, each uniform on $[0,1]$, with any joint distribution. They bid $a_1,a_2\ge0$. The higher bid wins and is paid, and equal bids win with the chance $\frac{1}{2}$ each. A joint distribution of values and bids is an equilibrium here if for each buyer $i$ the mean payoff $K_i$ is at least the mean payoff from any one fixed bid $\delta\ge0$ against the bids of the other. The mean revenue is $\text{Rev}=E[\max(a_1,a_2)]$. Let $m_2=E[\max(v_1,v_2)]$ and

$$R(K)=\int_0^1\frac{\max(q^2/2-K,0)}{q}\,dq,\qquad0\le K\le\frac{1}{2}.$$

*The number $\tilde{K}$.* For each $q$ the integrand is convex and falling in $K$. So $R$ is convex, and it is strictly decreasing from $R(0)=\frac{1}{4}$ to $R(\frac{1}{2})=0$. Since $\max(v_1,v_2)=\frac{1}{2}(v_1+v_2+|v_1-v_2|)$ and $E|v_1-v_2|\le E|v_1-\frac{1}{2}|+E|v_2-\frac{1}{2}|=\frac{1}{2}$, we have $\frac{1}{2}\le m_2\le\frac{3}{4}$. Let

$$g(k)=m_2-2k-R(k).$$

It is concave, $g(0)=m_2-\frac{1}{4}\gt0$ and $g(\frac{1}{2})=m_2-1\lt0$. So it has exactly one zero $\tilde{K}$ in $(0,\frac{1}{2})$, and $g(k)\ge0$ exactly for $k\le\tilde{K}$. The bound is $R(\tilde{K})=m_2-2\tilde{K}$.

## Part 1. The bound, and why no equilibrium reaches it

*A buyer's payoff limits the other's bids from below.* Let $M=a_j$ be the bid of the other buyer. If buyer $i$ always bids a little more than $\delta$, they win whenever $M\le\delta$. Letting the bid fall to $\delta$ gives

$$K_i\ge E\left[(v_i-\delta)1_{M\le\delta}\right]\ge\frac{q^2}{2}-\delta q,\qquad q=P(M\le\delta),$$

because the mean of a uniform value over an event of chance $q$ is least when the event holds the lowest values, and then it contributes $\frac{q^2}{2}$. For $q\gt0$ this says $\delta\ge\frac{q}{2}-\frac{K_i}{q}$. The right side rises with $q$. Let $Q(u)$ be the least $\delta$ with $P(M\le\delta)\ge u$. Then $Q(u)\ge\max(\frac{u}{2}-\frac{K_i}{u},0)$ for $0\lt u\lt1$, and

$$E[a_j]=\int_0^1Q(u)\,du\ge R(K_i).\qquad(1)$$

Taking $\delta=0$ shows $K_i\ge0$.

*The bound.* The good is always sold, so $K_1+K_2=E[v_{\text{win}}]-\text{Rev}\le m_2-\text{Rev}$. Put $k=\frac{1}{2}(m_2-\text{Rev})$. The smaller of $K_1$ and $K_2$, call it $K_i$, is at most $k$. By (1)

$$\text{Rev}\ge E[a_j]\ge R(K_i)\ge R(k).\qquad(2)$$

So $m_2-2k\ge R(k)$, that is $g(k)\ge0$, and $k\le\tilde{K}$. Hence $\text{Rev}=m_2-2k\ge m_2-2\tilde{K}=R(\tilde{K})$.

*It is not reached if $m_2\gt\frac{1}{2}$.* Suppose $\text{Rev}=R(\tilde{K})$. Then $k=\tilde{K}$, and all signs in (2) are equalities. Since $R$ is strictly decreasing, the smaller payoff is $K_i=\tilde{K}$. As $K_1+K_2\le2\tilde{K}$, the other is $\tilde{K}$ too, and $E[v_{\text{win}}]=m_2$. Now (1) holds for both buyers with the same number, so

$$E[a_1]\ge R(\tilde{K})=E[\max(a_1,a_2)]\quad\text{and}\quad E[a_2]\ge R(\tilde{K})=E[\max(a_1,a_2)].$$

So $a_1=\max(a_1,a_2)=a_2$ with probability one. But then each buyer wins with the chance $\frac{1}{2}$ whatever the values are, and $E[v_{\text{win}}]=\frac{1}{2}(E[v_1]+E[v_2])=\frac{1}{2}\lt m_2$. This is a contradiction.

The argument uses the uniform distribution only through the least contribution $\frac{q^2}{2}$ of an event. For the other distributions that the paper allows, its own function takes this place. That version is on paper only.

## Part 2. A prior for which the bound is the exact guarantee

*The prior.* The function $2w^2(1+\log w)$ is strictly increasing on $[\frac{2}{3},1]$. It is less than $1$ at $\frac{2}{3}$ (about $0.53$) and $2$ at $1$. So there is one $w$ in $(\frac{2}{3},1)$ with

$$2w^2(1+\log w)=1,\qquad\text{that is}\qquad w^2\log w=\frac{1}{2}-w^2.\qquad(3)$$

Let $v_1$ be uniform, $v_2=w-v_1$ if $v_1\le w$, and $v_2=v_1$ if $v_1\gt w$. Then $v_2$ is uniform too, and the pair has the same distribution when the buyers change places. We get

$$m_2=2\int_{w/2}^{w}x\,dx+\int_w^1x\,dx=\frac{3w^2}{4}+\frac{1-w^2}{2}=\frac{1}{2}+\frac{w^2}{4},$$

$$R\left(\frac{w^2}{2}\right)=\int_w^1\left(\frac{q}{2}-\frac{w^2}{2q}\right)dq=\frac{1-w^2}{4}+\frac{w^2}{2}\log w=\frac{1}{2}-\frac{3w^2}{4}=m_2-w^2,$$

where the third sign uses (3). So $\tilde{K}=\frac{w^2}{2}$.

*The bids.* Let $0\lt\varepsilon\le\frac{w^2}{4}$ and $\psi(x)=\frac{x^2-w^2}{2x}$, which rises from $\psi(w)=0$. The bids $(a_1,a_2)$ are

- $(0,\varepsilon)$ if $v_1\le\frac{w}{2}$, so that buyer 2, who has the higher value, wins;
- $(\varepsilon,0)$ if $\frac{w}{2}\lt v_1\le w$, so that buyer 1 wins;
- $\psi(v_1)+\varepsilon$ for both if $v_1\gt w$.

*Revenue and payoffs.* The revenue is $\varepsilon+\int_w^1\psi(x)\,dx=R(\tilde{K})+\varepsilon$. Buyer 1 has the payoff

$$\int_{w/2}^{w}(x-\varepsilon)\,dx+\frac{1}{2}\int_w^1\left(\frac{x}{2}+\frac{w^2}{2x}-\varepsilon\right)dx=\frac{3w^2}{8}+\frac{1-w^2}{8}-\frac{w^2}{4}\log w-\frac{\varepsilon}{2}=\frac{w^2}{2}-\frac{\varepsilon}{2},$$

again by (3). By symmetry buyer 2 has the same.

*No fixed bid is better.* By symmetry look at buyer 1 with a fixed bid $\delta$. Since $\varepsilon\le\frac{w^2}{4}$, the payoff above is at least $\frac{3w^2}{8}$.

- $\delta=0$: the bid ties for $\frac{w}{2}\lt v_1\le w$ and loses otherwise. The payoff is $\frac{1}{2}\cdot\frac{3w^2}{8}=\frac{3w^2}{16}$, which is less.
- $0\lt\delta\lt\varepsilon$: it wins for $\frac{w}{2}\lt v_1\le w$. The payoff is $\frac{3w^2}{8}-\frac{w\delta}{2}$, which is less.
- $\delta=\varepsilon$: it wins there and ties for $v_1\le\frac{w}{2}$. The payoff is $\frac{3w^2}{8}+\frac{w^2}{16}-\frac{3w\varepsilon}{4}=\frac{7w^2}{16}-\frac{3w\varepsilon}{4}$. The buyer's payoff exceeds this by $\frac{w^2}{16}+\varepsilon(\frac{3w}{4}-\frac{1}{2})\gt0$, since $w\gt\frac{2}{3}$.
- $\varepsilon\lt\delta\le\psi(1)+\varepsilon$: write $\delta=\psi(q)+\varepsilon$ with $w\lt q\le1$. It wins for $v_1\lt q$. The payoff is $\frac{q^2}{2}-q\delta=\frac{q^2}{2}-\frac{q^2-w^2}{2}-q\varepsilon=\frac{w^2}{2}-q\varepsilon$, which is less because $q\gt w\gt\frac{1}{2}$.
- $\delta\gt\psi(1)+\varepsilon$: it always wins. The payoff is $\frac{1}{2}-\delta\lt\frac{1}{2}-\frac{1-w^2}{2}-\varepsilon=\frac{w^2}{2}-\varepsilon$, which is less.

So the bids are an equilibrium with the revenue $R(\tilde{K})+\varepsilon$. Here $\varepsilon$ can be as small as one likes. With part 1, $R(\tilde{K})$ is the infimum of the revenue over all equilibria for this prior, and no equilibrium reaches it, since $m_2\gt\frac{1}{2}$. $\blacksquare$

## Example
Numerically $w=0.801374$, $m_2=0.660551$, $\tilde{K}=0.321100$ and $R(\tilde{K})=0.018349$. With $\varepsilon=0.001$ the revenue is about $0.01935$, and each payoff is about $0.32060$.
