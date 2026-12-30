> Priority note (30 December 2026). Answered earlier by others. FrontierEcon (Synth Laboratories), [FE232](https://github.com/synth-laboratories/econ/tree/main/solutions/FE232/v1/), an AI-generated solution dated 21 December 2026 and labelled by them 'Lean checked, human review pending'; we have not checked their Lean file, proves the same theorem according to their write-up. [FE1](https://github.com/synth-laboratories/econ/tree/main/solutions/FE1/v1/), committed shortly before it, had it under the added assumption that telling more never costs less. Our answer came later, on 26 December 2026, and our search had missed both. Not counted as solved here.

# The continuity axiom for the cost of information is redundant

Written by an AI, 26 December 2026. Theorem 1 is checked in `lean/PstContinuityAxiom.lean`, in places by other ways; Theorem 2, which is due to Bordoli and Iijima, is not.

Pomatto, Strack and Tamuz (2023) characterize the log-likelihood ratio (LLR) cost of information by four axioms, the last of which is continuity. They show for two states that a Blackwell monotone cost on bounded experiments needs no continuity, and conjecture that continuity is not required in general. We prove this for every finite number of states on the domain of their main theorem: invariance under Blackwell equivalence, additivity and linearity in dilution already give the LLR cost, without monotonicity. For bounded experiments and Blackwell monotone costs the result is due to Bordoli and Iijima (2025, Appendix B.3.3); we include a short proof. The main step is that additivity and linearity in dilution force the cost to be affine in mixtures of experiments.

## Setting and result

Let $\Theta=\{0,\dots,n\}$, $n\ge1$. An experiment $\mu=(S,(\mu_i)_{i\in\Theta})$ consists of mutually absolutely continuous probability measures on a measurable space $S$; $\ell_{ij}=\log d\mu_i/d\mu_j$. As in Pomatto, Strack and Tamuz (PST), $\mathcal E$ is the class of experiments for which all moments of $(\ell_{ij})_{j}$ under $\mu_i$ are finite, for every $i$. $\mathcal B\subset\mathcal E$ is the class with all $\ell_{ij}$ bounded, and $\mathcal F\subset\mathcal B$ the class with finite $S$. The product is $\mu\otimes\nu$; the dilution $\alpha\cdot\mu$ yields $\mu$ with probability $\alpha$ and an uninformative signal otherwise. A cost is a map $C$ with values in $\mathbb R_+=[0,\infty)$. The axioms are:

- (A1) $C(\mu)=C(\nu)$ if $\mu,\nu$ are Blackwell equivalent;

- (A2) $C(\mu\otimes\nu)=C(\mu)+C(\nu)$;

- (A3) $C(\alpha\cdot\mu)=\alpha C(\mu)$ for $\alpha\in[0,1]$.

Axiom 4 of PST is uniform continuity with respect to a metric $d_N$. An LLR cost is $L_\beta(\mu)=\sum_{i\ne j}\beta_{ij}D_{\mathrm{KL}}(\mu_i\|\mu_j)$ with all $\beta_{ij}\ge0$.

**Theorem 1**. *A map $C:\mathcal E\to\mathbb R_+$ satisfies (A1), (A2) and (A3) if and only if it is an LLR cost.*

**Theorem 2**. *A Blackwell monotone map $C:\mathcal B\to\mathbb R_+$ satisfies (A2) and (A3) if and only if it is an LLR cost. The same holds with $\mathcal F$ in place of $\mathcal B$.*

Theorem 1 is PST’s Theorem 1 without Axiom 4. Theorem 2 is their result for $\Theta=\{0,1\}$ (online appendix, Section H) for every finite $\Theta$. It was proved by Bordoli and Iijima (arXiv 2509.00229). PST print their conjecture twice. Section H of their online appendix speaks of bounded experiments, and that reading is settled in their paper. Section A speaks of the axiom in the main theorem, and that is what Theorem 1 answers. That an LLR cost has the stated properties is in PST. We prove the converses. Trivially $C(o)=0$ for an uninformative $o$, by (A3) with $\alpha=0$.

#### Mixtures.

For $\lambda\in[0,1]$ let $\lambda\mu+(1-\lambda)\nu$ be the experiment that performs $\mu$ with probability $\lambda$ and $\nu$ otherwise, and reveals which. The class of $\mu$ under Blackwell equivalence is given by the law $\bar\mu$ of $(\ell_{0j})_{j}$ under $\mu_0$, a probability on $\mathbb R^n$. In terms of these laws mixtures are mixtures, $\otimes$ is convolution, and an uninformative experiment is $\delta_0$, the unit of convolution. We write $\mu$ for its class, products as $\mu\nu$, and $1$ for the unit, so $\alpha\cdot\mu=1-\alpha+\alpha\mu$.

## Step 1: the cost is affine in mixtures

**Proposition 1**. *Under the hypotheses of Theorem 1 or 2, $C(\lambda\mu+(1-\lambda)\nu)=\lambda C(\mu)+(1-\lambda)C(\nu)$.*

*Proof for Theorem 1.* Let $\lambda\in(0,1)$, $0<\sigma\le 1/60$, $s=2\sigma\lambda$, $t=2\sigma(1-\lambda)$, $\tau=700\sigma^2<1$, and
$$
P=(1-s+s\mu)(1-t+t\nu),\qquad M=1-2\sigma+s\mu+t\nu,\qquad \rho=\sum_{m\ge0}2^{-m-1}\Bigl(\frac{\mu+\nu}2\Bigr)^m .
$$
$P$ is a product of two dilutions, $M$ is the $2\sigma$-dilution of $\lambda\mu+(1-\lambda)\nu$, and $\rho$ is an experiment with a geometric random number of repetitions, so $\rho\in\mathcal E$. We claim that there are $Y,Y'\in\mathcal E$ with
$$
\tag{1} P\,(1-\tau+\tau\rho)=M\,Y,\qquad M\,(1-\tau+\tau\rho)=P\,Y'.
$$
Given the claim, (A1)–(A3) and $C\ge0$ yield, with $c=\lambda C(\mu)+(1-\lambda)C(\nu)$ and $c'=C(\lambda\mu+(1-\lambda)\nu)$,
$$
2\sigma c+\tau C(\rho)=2\sigma c'+C(Y)\ge2\sigma c',\qquad 2\sigma c'+\tau C(\rho)=2\sigma c+C(Y')\ge 2\sigma c .
$$
Hence $|c-c'|\le 350\,\sigma\,C(\rho)$; since $\rho$ does not depend on $\sigma$, $\sigma\to0$ gives $c=c'$.

*The claim.* Compute with power series in commuting variables $X,Z$ and then put $X=\mu$, $Z=\nu$; every series below converges absolutely in total variation. Write $W=X+Z$, and $f\preccurlyeq g$ if each coefficient of $f$ is at most, in absolute value, that of $g$. Since $P-M=st(X-1)(Z-1)$,
$$
\frac PM=1+\epsilon,\quad \epsilon=\frac{st(X-1)(Z-1)}M;\qquad \frac MP=1+\epsilon',\quad \epsilon'=-\frac{st(X-1)(Z-1)}P .
$$
We have $st\le\sigma^2$, $(X-1)(Z-1)\preccurlyeq 1+W+W^2$, and, as $2\sigma\le1/30$, $1/M\preccurlyeq\frac{20}{19}\sum_m16^{-m}W^m$. Likewise $1/P\preccurlyeq(\frac{20}{19})^2\sum_{a,b}16^{-a-b}X^aZ^b\preccurlyeq(\frac{20}{19})^2\sum_m16^{-m}W^m$. As $(\frac{20}{19})^2(1+16+256)<304$,
$$
\epsilon,\epsilon'\preccurlyeq 304\,\sigma^2\sum_m16^{-m}W^m .
$$
Put $Y=(1+\epsilon)(1-\tau+\tau\rho)$, where $\rho=\frac12\sum_m4^{-m}W^m$. Then $Y=1-\tau+\tau\rho+(1-\tau)\epsilon+\tau\epsilon\rho$, and $\epsilon\rho\preccurlyeq 152\sigma^2\cdot\frac43\sum_m4^{-m}W^m\preccurlyeq 203\,\sigma^2\sum_m4^{-m}W^m$. The coefficients of $Y$ are therefore at least those of
$$
1-\tau+\Bigl(\frac\tau2-304\sigma^2-203\,\tau\sigma^2\Bigr)\sum_m4^{-m}W^m ,
$$
and the bracket equals $\sigma^2(46-142100\,\sigma^2)>0$ for $\sigma\le1/60$. So $Y$ has nonnegative coefficients. They sum to $1$ (put $X=Z=1$), and the sum of those of degree $m$ is at most a constant times $2^{-m}$. Thus $Y$ is a mixture of the experiments $\mu^a\nu^b$ with a random pair $(a,b)$ whose size has all moments, so $Y\in\mathcal E$. The same holds for $Y'=(1+\epsilon')(1-\tau+\tau\rho)$. ◻

*Proof for Theorem 2.* Let $s,t$, $P$ and $M$ be as above, and let $D_\tau=\tau\cdot(\mu\otimes\nu)$. (i) With $\tau=st/((1-s)(1-t))$, $P\otimes D_\tau$ dominates $M$: report $\mu$ if it succeeds (probability $s$); if it fails and $\nu$ succeeds report $\nu$ (probability $(1-s)t$); if both fail and $D_\tau$ succeeds report its $\nu$ part (probability $st$). (ii) With $\tau=st$, $M\otimes D_\tau$ dominates $P$: if $D_\tau$ succeeds report both its parts; otherwise report what $M$ yields, except that a result $\mu$ is discarded with such a probability that $\mu$ alone is reported with total probability $s(1-t)\le s(1-st)$, and likewise for $\nu$. By monotonicity, (A2) and (A3), $2\sigma|c-c'|\le O(\sigma^2)(C(\mu)+C(\nu))$. All experiments used are in $\mathcal B$, and in $\mathcal F$ if $\mu,\nu$ are. ◻

## Step 2: linear extension and a chain rule

Let $\mathcal P$ be the cone of tuples $z=(z_i)_{i\in\Theta}$ of nonzero finite mutually absolutely continuous measures on a common space for which all log-likelihood ratios have all moments, modulo equality of the measure on $\mathbb R^{n}$ that $z_0$ induces through $(\ell_{0j})_j$, together with the total masses that this measure determines. Addition is disjoint union. Write $|z|\in(0,\infty)^{\Theta}$ for the vector of total masses. Elements with $|z|=\mathbf 1$ are the classes of $\mathcal E$. An *atom* $[x]$, $x\in(0,\infty)^\Theta$, is a single signal with masses $x_i$. For an experiment $\nu$, $z\nu$ is the tuple of products $z_i\times\nu_i$, so $|z\nu|=|z|$.

By Proposition 1 and homogeneity $C$ extends to a linear functional on $V=\{m\in\operatorname{span}\mathcal P:|m|\in\mathbb R\mathbf 1\}$, nonnegative on $V\cap\mathcal P$. (If $m=p-p'\in V$ add to both $p$ and $p'$ the same atom so that both become multiples of experiments.) Each $m=p-p'$ in $\operatorname{span}\mathcal P$ is dominated by some $p+[x]\in V$, and $V$ has finite codimension. By M. Riesz’s extension theorem, applied to the cone $\mathcal P\cup\{0\}$, there is a linear $\widehat C:\operatorname{span}\mathcal P\to\mathbb R$, nonnegative on $\mathcal P$, with $\widehat C=C$ on $\mathcal E$. Put $H(x)=\widehat C([x])\ge0$; $H$ is homogeneous of degree one, and $\widehat C(z)=\sum_sH(z(s))$ for finite $z$. The same construction applies within $\mathcal B$ and $\mathcal F$.

**Lemma 1**. *For every experiment $\nu$ there is $a(\nu)\in\mathbb R^\Theta$ with $\widehat C(z\nu)-\widehat C(z)=a(\nu)\cdot|z|$ for all $z\in\mathcal P$. Moreover $a(\nu\otimes\nu')=a(\nu)+a(\nu')$ and $a(\nu)\cdot\mathbf 1=C(\nu)$.*

*Proof.* If $|z|=|z'|$, choose an atom $[x]$ with $|z|+x=r\mathbf 1$. Then $z+[x]=r\eta$ and $z'+[x]=r\eta'$ with experiments $\eta,\eta'$, and by (A2) $\widehat C((z+[x])\nu)-\widehat C(z+[x])=rC(\nu)=\widehat C((z'+[x])\nu)-\widehat C(z'+[x])$. So $\widehat C(z\nu)-\widehat C(z)$ depends only on $|z|$. As a function of $|z|\in(0,\infty)^\Theta$ it is additive and positively homogeneous, hence linear. The rest is clear since $|z\nu|=|z|$. ◻

## Step 3: automatic boundedness (Theorem 1)

**Lemma 2**. *Let $z^k\in\mathcal P$ have, for each $r$, moments of order $r$ (including total masses) bounded in $k$. Then $\sup_k\widehat C(z^k)<\infty$.*

*Proof.* Otherwise pass to a subsequence with $\widehat C(z^k)\ge2^k$. Then $z=\sum_k2^{-k}z^k\in\mathcal P$, and for each $J$, $z-\sum_{k\le J}2^{-k}z^k\in\mathcal P$, so $\widehat C(z)\ge J$. This contradicts $\widehat C(z)<\infty$. ◻

**Lemma 3**. *There is $K$ such that $|a(\nu)|\le K\eta^2$ whenever $0<\eta\le1$ and all $|\ell_{ij}|\le\eta$ for $\nu$. Moreover $H$ is locally bounded.*

*Proof.* Local boundedness of $H$ is Lemma 2 for atoms. Let $N=\lfloor\eta^{-2}\rfloor$. Under $\nu_i$ the variable $\ell_{ij}$ is bounded by $\eta$ and has mean $D_{\mathrm{KL}}(\nu_i\|\nu_j)\le\int(d\nu_i/d\nu_j-1)^2d\nu_j\le(e^\eta-1)^2\le e^2\eta^2$. So under $\nu_i^{\otimes N}$ the log-likelihood ratio is a sum of $N$ independent terms bounded by $\eta$, with mean at most $e^2$, and its moments are bounded by constants independent of $\nu$ and $\eta$. Hence for each fixed $x$, $\widehat C([x]\nu^{\otimes N})$ is bounded over all such $\nu,\eta$, by Lemma 2, and it is nonnegative. By Lemma 1, $|N a(\nu)\cdot x|\le K_x$. Using $n+1$ linearly independent $x$ gives $N|a(\nu)|\le K'$. ◻

## Step 4: finite experiments

**Proposition 2**. *There are $\beta_{ij}\ge0$ and $b\in\mathbb R^\Theta$ with $b\cdot\mathbf 1=0$ such that $H(x)=\sum_{i\ne j}\beta_{ij}x_i\log(x_i/x_j)+b\cdot x$. In particular $C=L_\beta$ on $\mathcal F$.*

*Proof.* *$H$ is continuous.* Under the hypotheses of Theorem 2, merging two signals is a garbling, so $H(x+x')\le H(x)+H(x')$ (complete $[x]+[x']$ to a multiple of an experiment); a homogeneous subadditive function is convex, hence continuous. Under those of Theorem 1, let $w\in\mathbb R^\Theta$, $\delta$ small, and let $y^\delta$ be the experiment with the two signals $\frac12(\mathbf 1\pm\delta w)$. Lemma 1 with $z=[x]$ gives
$$
\tag{2}\tfrac12H(x\circ(\mathbf 1+\delta w))+\tfrac12H(x\circ(\mathbf 1-\delta w))-H(x)=a(y^\delta)\cdot x ,
$$
where $\circ$ is the coordinatewise product. By Lemma 3 the right side is at least $-K_1\delta^2|w|^2|x|$ for $\delta|w|\le\frac14$. So near each point $H(x)+K_2|x|^2$ is midpoint convex, and it is locally bounded, hence it is convex and $H$ is continuous.

*Smoothing.* Let $\varrho_\varepsilon$ be a smooth probability density on $\mathbb R^\Theta$ supported in the $\varepsilon$-ball and $H_\varepsilon(x)=\int H(x\circ e^{u})\varrho_\varepsilon(u)\,du$. This is smooth and homogeneous of degree one, and by (2) at $x\circ e^u$, its second differences (2) are linear in $x$, for each $w$ and $\delta$. Divide by $\delta^2$ and let $\delta\to0$: for each $w$, $\sum_{i,j}w_iw_jx_ix_j\partial_{ij}H_\varepsilon(x)$ is a pointwise limit of linear functions of $x$, so linear. By polarization there are constants $A^k_{ij}=A^k_{ji}$ with
$$
x_ix_j\,\partial_{ij}H_\varepsilon(x)=\sum_kA^k_{ij}x_k .
$$
For distinct $i,j,l$, $\partial_l\partial_{ij}H_\varepsilon=A^l_{ij}/(x_ix_j)$ and $\partial_j\partial_{il}H_\varepsilon=A^j_{il}/(x_ix_l)$ are equal for all $x$, so $A^l_{ij}=0$. Hence for $i\ne j$, with $\beta^\varepsilon_{ij}=-A^i_{ij}$,
$$
\partial_{ij}H_\varepsilon=-\frac{\beta^\varepsilon_{ij}}{x_j}-\frac{\beta^\varepsilon_{ji}}{x_i}=\partial_{ij}\sum_{k\ne l}\beta^\varepsilon_{kl}x_k\log\frac{x_k}{x_l}.
$$
Both functions are homogeneous of degree one, so $\sum_jx_j\partial_{ij}=0$ for both and the diagonal second derivatives agree too. Their difference is affine and homogeneous, so linear. Thus $H_\varepsilon$ lies in the finite-dimensional space spanned by the functions $x_i\log(x_i/x_j)$ and $x_i$. This space is closed under pointwise limits and $H_\varepsilon\to H$, so $H$ lies in it: $H$ has the stated form with real $\beta_{ij}$. An uninformative experiment costs $0$, so $b\cdot\mathbf 1=H(\mathbf 1)=0$, and $C(y)=\sum_sH(y(s))=L_\beta(y)$ for $y\in\mathcal F$.

*Signs.* Fix $i\ne j$ and $m\ge2$, and let $y$ have two signals, the first with masses $x_i=\frac12$, $x_j=\frac12e^{-T}$ and $x_k=\frac1{2m}$ for other $k$. As $T\to\infty$, $L_\beta(y)=\frac T2\bigl(\beta_{ij}+\frac1m\sum_{k\ne i,j}\beta_{kj}\bigr)+O(1)$ with $m$ fixed. Since $C\ge0$, the bracket is nonnegative; let $m\to\infty$. ◻

## Step 5: all experiments

*End of the proof of Theorem 2.* Let $\mu\in\mathcal B$. Its posteriors for the uniform prior lie in a compact subset of the open simplex. Cut a neighbourhood of this set into finitely many simplices of diameter at most $\eta$. Merging all signals with posterior in one cell gives $\mu^-\in\mathcal F$ dominated by $\mu$; replacing each posterior by a lottery over the vertices of its cell with the same mean gives $\mu^+\in\mathcal F$ that dominates $\mu$. So $L_\beta(\mu^-)=C(\mu^-)\le C(\mu)\le C(\mu^+)=L_\beta(\mu^+)$. $L_\beta$ is the integral over posteriors of a function that is uniformly continuous on compact subsets of the open simplex, so both ends tend to $L_\beta(\mu)$ as $\eta\to0$. ◻

*End of the proof of Theorem 1.* For $z\in\mathcal P$ let $\widehat L(z)=\sum_{i\ne j}\beta_{ij}\int\log\frac{dz_i}{dz_j}dz_i+b\cdot|z|$ and $D=\widehat C-\widehat L$. $D$ is linear and vanishes on atoms by Proposition 2. Since $\widehat L(z\nu)-\widehat L(z)=\sum\beta_{ij}|z|_iD_{\mathrm{KL}}(\nu_i\|\nu_j)$, Lemmas 1 and 3 give $K''$ with
$$
\tag{3}|D(z\nu)-D(z)|\le K''\eta^2|z|\quad\text{if all }|\ell_{ij}|\le\eta\text{ for }\nu .
$$

*Bounded $z$.* If the log-likelihood ratios of $z$ are bounded, cut their range into finitely many cells of diameter at most $\eta/2$ and let $z=\sum_cz^c$ accordingly, with $x^c=|z^c|$. Then $z^c=[x^c]\nu^c$ where $\nu^c_i=z^c_i/x^c_i$ is an experiment. On cell $c$ each $\log dz_i/dz_j$ varies by at most $\eta/2$ and $\log(x^c_i/x^c_j)$ lies in the closed convex hull of its range, so $\nu^c$ has log-likelihood ratios at most $\eta$. By (3), $|D(z)|\le\sum_c|D([x^c]\nu^c)-D([x^c])|\le K''\eta^2\sum_c|x^c|$. The last sum is bounded, so $D(z)=0$.

*General $z$.* Let $\tau_k$ be the part of $z$ on which some $|\ell_{ij}|>k$. If $\tau_k=0$ for some $k$ we are done. Otherwise $D(z)=D(\tau_k)$ for every $k$, by the bounded case. Since $\widehat L(\tau_k)\to0$, $\widehat C(\tau_k)\to D(z)$, so $D(z)\ge0$. Suppose $D(z)=2\varepsilon>0$. Every moment of $\tau_k$ tends to $0$, so there are $k_1<k_2<\cdots$ with $\widehat C(\tau_{k_r})\ge\varepsilon$ and all moments of $\tau_{k_r}$ of order at most $r$ below $2^{-r}$. Then $z^*=\sum_r\tau_{k_r}\in\mathcal P$ and $\widehat C(z^*)\ge\sum_{r\le J}\widehat C(\tau_{k_r})\ge J\varepsilon$ for every $J$, which is impossible. So $D(z)=0$. For $z=\mu\in\mathcal E$ this is $C(\mu)=L_\beta(\mu)+b\cdot\mathbf 1=L_\beta(\mu)$. ◻

## Remarks

(1) Continuity is used nowhere; finiteness and nonnegativity of $C$ on all of $\mathcal E$ replace it, in Lemma 2 and at the end. (2) (A3) is used only in Step 1. (3) We do not claim Theorem 1 with $\mathcal B$ in place of $\mathcal E$: the experiment $\rho$ of Step 1 is unbounded. There we assume monotonicity.

## References

- L. Pomatto, P. Strack and O. Tamuz, The cost of information: the case of constant marginal costs, *American Economic Review* 113(5), 2023, and online appendix, Sections A and H.
- Bordoli and Iijima, Convex Cost of Information via Statistical Divergence, arXiv 2509.00229, 2025, Appendix B.3.3.
