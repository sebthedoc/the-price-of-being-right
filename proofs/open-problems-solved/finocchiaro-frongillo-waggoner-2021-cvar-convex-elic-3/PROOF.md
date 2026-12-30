# A convex loss in two dimensions for conditional value at risk

A conjecture of Finocchiaro, Frongillo and Waggoner, Unifying Lower Bounds on Prediction Dimension of Consistent Convex Surrogates, NeurIPS 2021, page 9, and arXiv 2102.08218, version 1, Section 6, page 12, says that at least three dimensions are needed. It is false for distributions on a common interval that is bounded below. For distributions on the whole real line we claim nothing. Synth Laboratories claim ([solutions/FE254](https://github.com/synth-laboratories/econ/tree/main/solutions/FE254)) that the minimum there is three, for distributions with a positive continuous density and a finite mean (commit of 21 December 2026, labelled by them 'Lean checked, human review pending'). We have not checked their claim. The file `MeasureCVaR.lean` proves the theorem.

## Setting
Let $0\lt\alpha\lt1$. For a random payoff $Y$ with a finite mean put

$$g(r)=\frac{1}{\alpha}E\max(0,r-Y)-r,\qquad c=\inf_r g(r).$$

The number $c$ is the conditional value at risk of $Y$. The function $g$ is finite and convex, hence continuous. It is at least $-r$, which grows without limit as $r\to-\infty$. It is also at least $\frac{1}{\alpha}(r-EY)-r$, which grows without limit as $r\to\infty$, since $\frac{1}{\alpha}\gt1$. So $g$ takes its least value $c$ at some $q$.

## Theorem
Let $m$ be a real number and $b=m-1$. Put

$$L(u_1,u_2,y)=\max\left(u_1,\left(1-\frac{1}{\alpha}\right)u_1-u_2(y-b)+\frac{u_2^2}{2}\right),\qquad \psi(u_1,u_2)=-u_2-b.$$

For each $y$ the loss $L$ is finite and convex on the whole plane. If $Y$ has a finite mean and is never below $m$, then $E L(u_1,u_2,Y)$ is finite for every report, it has a least value, and $\psi(u_1,u_2)=c$ at every report where the least value is taken.

## Step 1: convex and finite
The first entry of the maximum is linear in $(u_1,u_2)$. The second is a linear function plus $\frac{1}{2}u_2^2$. Both are convex, so their maximum is convex. Both grow at most linearly in $y$, so the expected loss is finite.

## Step 2: the risk lies below $-b$
Since $Y\ge m$, we have $g(m)=-m$. So $c\le-m\lt-(m-1)=-b$. Put $s=-c-b$. Then $s\gt0$; in fact $s\ge1$.

## Step 3: reports with $u_2\gt0$
Choose $t$ by

$$u_1=\alpha\left(\frac{u_2^2}{2}-u_2(t-b)\right).$$

For fixed $u_2$ each $u_1$ belongs to exactly one $t$. The second entry of the maximum minus the first is

$$-\frac{u_1}{\alpha}-u_2(y-b)+\frac{u_2^2}{2}=u_2(t-b)-u_2(y-b)=u_2(t-y).$$

So $L=u_1+u_2\max(0,t-y)$, and

$$E L=\alpha\left(\frac{u_2^2}{2}+u_2\left(g(t)+b\right)\right)\ge\alpha\left(\frac{u_2^2}{2}+u_2(c+b)\right)=\alpha\left(\frac{u_2^2}{2}-u_2s\right)=-\frac{\alpha s^2}{2}+\frac{\alpha(u_2-s)^2}{2}.$$

With $u_2=s$ and $t=q$ there is equality, and the value is $-\frac{\alpha s^2}{2}\lt0$. If $u_2\ne s$ the value is larger.

## Step 4: reports with $u_2=0$
Here $L=\max(u_1,(1-\frac{1}{\alpha})u_1)$. The factor $1-\frac{1}{\alpha}$ is negative, so one of the two entries is at least $0$. The expected loss is at least $0$, which is more than $-\frac{\alpha s^2}{2}$.

## Step 5: reports with $u_2\lt0$
Write $u_2=-w$ with $w\gt0$, and choose $t$ by $u_1=\alpha(\frac{w^2}{2}+w(t-b))$. As in Step 3, the second entry minus the first is $w(y-t)$, so

$$L=\frac{\alpha w^2}{2}+w\left(\alpha(t-b)+\max(0,y-t)\right).$$

Let $y\ge m\gt b$. If $t\ge b$, both terms in the bracket are at least $0$. If $t\lt b$, the bracket is $\alpha(t-b)+(y-t)$, and since $y-t\gt b-t$ it is more than $(1-\alpha)(b-t)\gt0$. So the expected loss is at least $\frac{\alpha w^2}{2}\gt0$.

## Conclusion
The least expected loss is $-\frac{\alpha s^2}{2}$. It is taken at $u_2=s$ with $t=q$, and at no report with $u_2\ne s$. So at every best report $u_2=s=-c-b$, and the link gives $-u_2-b=c$. $\blacksquare$

The first number of a best report need not be unique: every $q$ at which $g$ is least gives one.

## The example
Let $Y$ be $1$, $2$ or $3$ with equal chances, $\alpha=\frac{1}{3}$, $m=1$ and $b=0$. Then $g(1)=-1$ and $g(2)=3\cdot\frac{1}{3}-2=-1$, and $g$ is equal to $-1$ between them and larger elsewhere. So $c=-1$ and $s=1$. The least expected loss is $-\frac{1}{3}\cdot\frac{1}{2}=-\frac{1}{6}$. The threshold $q=1$ gives $u_1=\frac{1}{3}(\frac{1}{2}-1)=-\frac{1}{6}$, and $q=2$ gives $u_1=\frac{1}{3}(\frac{1}{2}-2)=-\frac{1}{2}$. Both have $u_2=1$, and the link gives $-1$.
