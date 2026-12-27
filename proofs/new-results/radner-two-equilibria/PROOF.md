# Two Radner equilibria with exponential utilities for the same data

*Provenance.* The proof was found, written and reviewed by AI systems. A separate AI session, with no part in the solution, reviewed the argument in three rounds; the first two found errors, which were repaired. The proof is on paper: it is *not machine-checked*, and no human referee has examined it.

## 0. Statement

The paper is L. Escauriaza, D. C. Schwarz and H. Xing, *Radner equilibrium and systems of quadratic BSDEs with discontinuous generators*, Ann. Appl. Probab. 32 (2022) 3492–3536, [arXiv:2008.03500v3](https://arxiv.org/abs/2008.03500v3); below [ESX]. Remark 3.5 there says: "Uniqueness of equilibrium remains an important open question, which we left for future investigation."

*Theorem.* For two agents with equal risk tolerances and a two-dimensional Brownian state, there exist terminal data satisfying Assumption 3.3 of [ESX] for which at least two Radner equilibria in the sense of Definition 2.1 have distinct stock price processes. The drift of the state is zero and its diffusion matrix is the identity. The dividend is $`C^3`$ with Gaussian decay. Both equilibria have bounded Markovian gradients and stock volatility nonzero almost everywhere with respect to time times probability. Thus Assumption 3.3 alone does not ensure uniqueness.

Not asserted: different initial prices, an exact number of equilibria, a positive lower bound for the volatility, multiplicity for a fixed dividend at arbitrarily short horizons, or priority over every later publication.

*Idea.* Unhedgeable risk depends on the stock volatility only through its direction. Where the price is nearly flat, a tiny disturbance turns that direction and so has an effect that is not proportionally tiny. The dividend has infinitely many plateaus, at space scales $`\sqrt{\tau_n}\to0`$ around one point. Each plateau turns a disturbance left by the finer plateaus into a new one of a size that hardly depends on the input. The disturbance therefore survives when its seed at the terminal time is sent to zero. Its sign survives too, and the two signs give two equilibria, mirror images of each other.

*Notation.* $`X=(y,z)\in\mathbb R^2`$, $`r=|X|`$, $`u=r^2/2`$, $`L=\tfrac12\Delta`$, $`P_s=e^{sL}`$, $`p_s`$ the heat kernel $`\frac{1}{2\pi s}e^{-r^2/2s}`$. $`T(y,z)=(-y,z)`$; indices $`e,o`$ denote even and odd parts in $`y`$. $`C,c>0`$ depend only on fixed parameters (listed in 6.7), never on $`n`$, $`N`$, the tuning parameters or $`\varepsilon`$. "log" is $`\log(1/a)`$.

## 1. Reduction to a linear system with a nonlinear potential

Let $`s=1-t`$. For Markov solutions $`v=(v^0,v^1,v^2)(s,x)`$ of the system (8) of [ESX] with $`\alpha^1=\alpha^2=\frac12`$, $`b=0`$, $`\sigma=I`$, we have $`v_s=Lv+f(Dv)`$, where $`v^0=S`$ is the price, $`v^i`$ is the certainty equivalent of agent $`i`$, and with $`\Gamma=Dv^0+\frac12(Dv^1+Dv^2)`$

```math
f^0=-\Gamma\cdot Dv^0,\qquad f^i=\tfrac12|\Pi(\Gamma-Dv^i)|^2-\tfrac12|Dv^i|^2,
```

$`\Pi`$ being the orthogonal projection on the line of $`DS`$ ($`\Pi=0`$ if $`DS=0`$). Put $`G=v^0+\frac12(v^1+v^2)`$, $`q=v^1-v^2`$. Then $`\Gamma=DG`$ and $`\Gamma-Dv^{1,2}=DS\mp\frac12Dq`$. Subtracting, $`f^1-f^2=-DS\cdot Dq-\frac12Dq\cdot(Dv^1+Dv^2)=-DG\cdot Dq`$. Adding, $`f^0+\frac12(f^1+f^2)=-\frac12|DG|^2-c`$ with

```math
c=\tfrac18|Dq-\Pi Dq|^2 .
```

Hence $`S_s=LS-DG\cdot DS`$, $`q_s=Lq-DG\cdot Dq`$, $`G_s=LG-\frac12|DG|^2-c`$. With $`H=e^{-G}`$, $`M=HS`$, $`\mathcal N=Hq`$ this is equivalent to

```math
U_s=LU+cU\qquad\text{for } U=H,M,\mathcal N. \tag{1.1}
```

For any constant $`k`$, $`M-kH`$ also solves (1.1). Conversely $`v^0=S`$, $`v^{1,2}=G-S\pm q/2`$.

*Initial data at $`s=0`$.* $`G=0`$ and $`q=\eta\,y\chi`$ with $`\chi\in C_c^\infty`$ even in $`y`$ and in $`z`$, $`\chi=1`$ on $`|x|\le1`$, and $`\eta>0`$ a small constant. So $`g^{1,2}=-g^0\pm\frac12\eta y\chi`$. The dividend $`g^0`$ is built in Section 3.

*Reflection.* If $`(S,q,G)`$ solves the system, so does $`(S\circ T,-q\circ T,G\circ T)`$. If $`g^0`$ is even in $`y`$, the data are the same.

## 2. The model coefficient

For $`p\ne0`$ let $`F(p)=\frac18|e_y-(e_y\cdot p)p/|p|^2|^2=\frac18\left(1-p_y^2/|p|^2\right)`$. Let $`j\ge2`$ and $`Q=P_sr^{2j}`$. $`Q`$ is a polynomial in $`r^2,s`$ with positive coefficients, $`DQ=X\mathsf q`$ and

```math
c(r^2+s)^{j-1}\le\mathsf q\le C(r^2+s)^{j-1}.
```

Let $`w_1=\frac ys p_s`$, so $`\int yw_1\,dX=1`$ and $`|Dw_1|\le Cs^{-2}(1+r^2/s)e^{-r^2/2s}`$. Define, pairing mirror points *before* integrating,

```math
C_j=\int_0^\infty\!ds\int_{y>0}y\,\big[F(D(w_1-Q))(X)-F(D(w_1-Q))(TX)\big]\,dX. \tag{2.1}
```

*Pairing inequality.* Let $`V`$ be a vector field, $`V^T(X)=T\,V(TX)`$, $`V'_e=\frac12(V+V^T)`$, $`V'_o=\frac12(V-V^T)`$. For $`\varepsilon\ge0`$ let $`F_\varepsilon(p)=\frac18(1-p_y^2/(|p|^2+\varepsilon^2))`$. Then

```math
|F_\varepsilon(V(X))-F_\varepsilon(V(TX))|\le C\min\Big(1,\frac{|V'_o|}{|V'_e|},\frac{|V'_e|}{|V'_o|}\Big)(X), \tag{2.2}
```

uniformly in $`\varepsilon`$. Indeed $`F_\varepsilon\circ T=F_\varepsilon`$, so the left side is $`|F_\varepsilon(V'_e+V'_o)-F_\varepsilon(V'_e-V'_o)|`$. Since $`|DF_\varepsilon(p)|\le C/|p|`$, the bound with $`|V'_o|/|V'_e|`$ follows by integrating along the segment if $`|V'_o|\le\frac12|V'_e|`$, and is trivial otherwise. As $`F_\varepsilon`$ is even, $`F_\varepsilon(V'_e-V'_o)=F_\varepsilon(V'_o-V'_e)`$, which exchanges the roles. If both vectors vanish, use the trivial bound 1.

*Lemma 1.* For $`j\ge2`$ the integral (2.1) converges absolutely, with majorant $`Crg`$, where for a fixed small $`\delta>0`$

```math
g(s,X)=\min\Big(1,\frac{s^{-2}e^{-r^2/2(1+2\delta)s}}{r(r^2+s)^{j-1}}\Big),\qquad \int_0^\infty ds\int rg\,dX<\infty, \tag{2.3}
```

and $`C_j>0`$.

*Proof.* The majorant is (2.2), the polynomial factor being absorbed in the wider Gaussian. For $`s\ge1`$, $`\int rg\,dX\le s^{-2-(j-1)}\int e^{-r^2/2(1+2\delta)s}dX\le Cs^{-j}`$. For $`s\le1`$, the region $`r^2\le C's\log(2/s)`$ has $`\int r\,dX\le C(s\log(2/s))^{3/2}`$, integrable in $`s`$. Outside it, for $`C'`$ large, $`g\le Ce^{-r^2/8s}`$ (the powers $`s^{-2}r^{1-2j}`$ are beaten by part of the Gaussian). This is integrable.

*Sign.* Fix $`s,r`$; $`X=r(\cos\vartheta,\sin\vartheta)`$. With $`\varphi=p_s/s`$, $`D(w_1-Q)=\varphi\,[e_y-(\frac ys+\frac{\mathsf q}\varphi)X]`$. Put $`\rho=r^2/s`$, $`\mu=r\mathsf q/\varphi>0`$, $`\upsilon=\rho\cos\vartheta+\mu`$. The bracket is $`e_y-\upsilon(\cos\vartheta,\sin\vartheta)`$. So $`\int_0^{2\pi}yF\,d\vartheta=\frac r8J(\rho,\mu)`$,

```math
J=\int_0^{2\pi}\cos\vartheta\,\frac{\upsilon^2\sin^2\vartheta}{\upsilon^2-2\upsilon\cos\vartheta+1}\,d\vartheta .
```

Let $`\zeta=e^{i\vartheta}`$, $`\mathcal P(\zeta)=\upsilon\zeta-1=B\zeta^2+\mu\zeta+A`$ with $`B=\rho/2`$, $`A=\rho/2-1`$, and $`R(\zeta)=A\zeta^2+\mu\zeta+B`$. On $`|\zeta|=1`$, $`\overline{\mathcal P}=\zeta^{-2}R`$, and the fraction is $`(\operatorname{Im}\mathcal P)^2/|\mathcal P|^2=\frac12(1-\operatorname{Re}(\mathcal P/\overline{\mathcal P}))`$. As $`\int\cos\vartheta\,d\vartheta=0`$,

```math
J=-\tfrac12\operatorname{Re}\oint\frac{(\zeta^2+1)\,\mathcal P(\zeta)}{2R(\zeta)}\frac{d\zeta}{i}=-\frac\pi2\operatorname{Re}\sum_{R(\zeta_0)=0,\,|\zeta_0|<1}\frac{(\zeta_0^2+1)\mathcal P(\zeta_0)}{R'(\zeta_0)}
=-\frac\pi2\operatorname{Re}\sum\frac{\zeta_0^4-1}{R'(\zeta_0)},
```

because at a zero of $`R`$, $`\mu\zeta_0=-A\zeta_0^2-B`$ and $`\mathcal P(\zeta_0)=(B-A)(\zeta_0^2-1)=\zeta_0^2-1`$. This holds when $`R`$ has no double zero inside and no zero on the circle, that is off a null set. Now $`R(0)=B>0`$, $`R(1)=\rho-1+\mu`$, $`R(-1)=\rho-1-\mu`$.

- $`\rho>1`$, $`\rho\neq2`$. The product of the zeros is $`B/A`$ with $`|B/A|>1`$. So at most one zero is inside, and non-real pairs are outside. If $`\mu<\rho-1`$, then $`R(\pm1),R(0)>0`$, so the number of zeros inside is even, hence 0, and $`J=0`$. If $`\mu>\rho-1`$, then $`R(-1)<0<R(0),R(1)`$: one zero inside, in $`(-1,0)`$, with $`R'>0`$, so $`J>0`$.
- $`\rho<1`$. Then $`A<0<B`$: two real zeros of opposite sign, and $`R(-1)<0<R(0)`$, so the negative one $`\zeta_-`$ is in $`(-1,0)`$ with $`R'(\zeta_-)>0`$. If $`\mu>1-\rho`$, $`R(1)>0`$ and the positive zero is outside: $`J>0`$. If $`\mu<1-\rho`$, the positive zero $`\zeta_+`$ is inside too, $`R'(\zeta_+)=-R'(\zeta_-)`$, and the sum is $`(\zeta_-^4-\zeta_+^4)/R'(\zeta_-)<0`$, since $`\zeta_++\zeta_-=-\mu/A>0`$. So $`J>0`$.

Thus $`J\ge0`$ a.e. and $`J>0`$ for $`\rho<1`$, so $`C_j>0`$. $`\square`$

## 3. Data

*Profile.* $`\Phi_j(u)=e^{-u}\sum_{k<j}u^k/k!`$, so $`\Phi_j'(u)=-u^{j-1}e^{-u}/(j-1)!`$. Fix $`0<x_1<\dots<x_5`$ and

```math
\Sigma(X)=\sum_{i=1}^5a_i\Phi_j(u/x_i),\qquad a_i=\prod_{l\ne i}\frac{x_l}{x_l-x_i}.
```

The $`a_i`$ are the Lagrange basis polynomials at $`0`$: $`\sum_ia_i\pi(x_i)=\pi(0)`$ for polynomials $`\pi`$ of degree $`\le4`$. Consequently:

- $`\sum a_i=1`$, and since $`\int r^{2k}\Phi_j(u/x)\,dX`$ is a constant times $`x^{k+1}`$, $`\int r^{2k}\Sigma\,dX=0`$ for $`k=0,1,2,3`$. For $`k=4`$ the integral is a nonzero multiple of $`\sum a_ix_i^5=\prod x_i\ne0`$. By symmetry all moments of $`\Sigma`$ of degree $`\le7`$ vanish.
- $`1-\Sigma=c_\Sigma r^{2j}+O(r^{2j+2})`$ with $`c_\Sigma=\frac{1}{2^jj!}\sum a_ix_i^{-j}>0`$: the sum is the value at $`0`$ of the interpolant of $`x\mapsto x^{-j}`$, and each term $`f[x_1,\dots,x_k]\prod_{l<k}(0-x_l)`$ of its Newton form is positive, as divided differences of $`x^{-j}`$ alternate in sign.
- $`|1-\Sigma|,\ |1-\Phi_j|\le C\min(1,r^{2j})`$, and $`|\Sigma|,|\Phi_j|\le Ce^{-r^2/C}`$.

*Parameters.*

```math
j=200,\quad\tau_{n+1}=\tau_n^3,\quad\kappa_n=\tau_n^2,\quad\sigma=\tfrac{10}{388},\qquad 403\,\sigma=3(\tfrac92+5\sigma)-\tfrac72. \tag{3.1}
```

```math
g^0(x)=\sum_{n\ge n_0}\kappa_n[\Sigma+\theta_n\Phi_j]{}(x/\sqrt{\tau_n}),\qquad|\theta_n|\le C_1\eta^2\tau_n .
```

A derivative of order $`h\le3`$ of the $`n`$-th term is $`O(\tau_n^{2-h/2})`$ times one common Gaussian. So $`g^0\in C^3`$ has Gaussian decay with its derivatives, and lies in $`W^2_2\cap W^2_\infty`$. It is even in $`y`$ and in $`z`$. For small $`\tau_{n_0}`$, $`g^0(0)>0`$, while $`g^0\to0`$ at infinity, so $`Dg^0\not\equiv0`$. Hence Assumption 3.3 of [ESX] holds for $`(g^0,g^1,g^2)`$, whatever the $`\theta_n`$.

## 4. Approximating problems

*Regularization.* Let $`V=H\,DM-M\,DH=H^2DS`$. It does not change if $`M`$ is replaced by $`M-kH`$. For $`\varepsilon>0`$ replace $`c`$ by

```math
c_\varepsilon=\tfrac18\Big(|Dq|^2-\frac{(V\cdot Dq)^2}{|V|^2+\varepsilon^2}\Big),\qquad0\le c_\varepsilon\le\tfrac18|Dq|^2. \tag{4.1}
```

It is locally Lipschitz in $`(H,M,\mathcal N,DH,DM,D\mathcal N)`$ for $`H\ge1`$ and commutes with the reflection of Section 1.

*Bounds.* Local existence and uniqueness in $`C^1_b`$ follow from the mild formulation. By the maximum principle $`|q|\le C\eta`$. Let $`\mathcal Q=\sup|Dq|`$ up to time $`s\le1`$. From $`H_s=LH+c_\varepsilon H`$, $`H(0)=1`$: $`1\le H\le e^{\mathcal Q^2/8}`$ and $`|DH|,|DG|\le C\mathcal Q^2e^{\mathcal Q^2/8}\sqrt s`$. From $`q_s=Lq-DG\cdot Dq`$: $`\mathcal Q\le C_0\eta+C\mathcal Q^3e^{\mathcal Q^2/8}`$. By continuity $`\mathcal Q\le2C_0\eta`$ for $`\eta\le\eta_0`$. $`M`$ solves a linear equation with bounded potential. So solutions exist on $`[0,1]`$, are unique, depend continuously on the data in $`C^1_b`$, and with $`h=H-1`$

```math
0\le c_\varepsilon\le C\eta^2,\qquad0\le h\le C\eta^2s,\qquad|Dh|\le C\eta^2\sqrt s. \tag{4.2}
```

For $`|x|\le\frac12`$: $`|Dq-\eta e_y|\le Ce^{-c/s}\eta+C\int_0^s(s-s')^{-1/2}\eta^2\sqrt{s'}\,\eta\,ds'\le C\eta s`$. As $`c_\varepsilon`$ is quadratic in $`Dq`$,

```math
c_\varepsilon=\eta^2F_\varepsilon(V)+O(\eta^2s)\quad(|x|\le\tfrac12). \tag{4.3}
```

*Truncation and seed.* For $`N>n_0`$ keep the terms $`n\le N`$ of $`g^0`$ and add, with $`t=\tau_{N+1}`$, the seed

```math
\pm D_N\frac y{t}p_t(x),\qquad D_N=t^{9/2+5\sigma}. \tag{4.4}
```

Its derivatives of order $`h`$ are $`O(t^{3+5\sigma-h/2})`$; it tends to 0 in $`C^3`$. The regularization $`\varepsilon_N`$ is chosen in 6.4. By uniqueness all approximate solutions are even in $`z`$ ($`q`$, $`S`$, $`G`$ alike), and the two signs give mirror images.

*Splitting.* Let $`k_n=\sum_{m\le n}\kappa_m(1+\theta_m)`$ and $`M-k_nH=A_n+B_n`$, where $`A_n,B_n`$ solve the linear equation (1.1) with the *actual* $`c_\varepsilon`$; $`A_n`$ starts from the terms $`m>n`$ and the seed, $`B_n`$ from $`\sum_{m\le n}\kappa_m[\Sigma+\theta_m\Phi_j-(1+\theta_m)]{}(x/\sqrt{\tau_m})`$.

*Stage units.* For stage $`n`$ let $`a=\tau_n`$ and write $`x=\sqrt a\,X`$, time $`=as`$, amplitude in units $`\kappa_n`$. In these units (1.1) is $`U_s=LU+ac_\varepsilon U`$, and (4.2) reads $`0\le h\le C\eta^2as`$, $`|Dh|\le C\eta^2a\sqrt s`$. Stage $`n`$ lives on $`0\le s\le s_*:=a^{-2/3}`$, i.e. up to physical time $`\tau_{n-1}`$ (with $`\tau_{n_0-1}:=\tau_{n_0}^{1/3}`$). Put $`A=A_{n-1}/\kappa_n`$. Its initial value is

```math
A(0)=\Sigma+\theta_n\Phi_j+f,\quad|f|\le Ca^4e^{-r^2/Ca^2},\ |Df|\le Ca^3e^{-r^2/Ca^2},\ \|f\|_1\le Ca^6, \tag{4.5}
```

$`f`$ collecting the finer terms ($`\kappa_{n+1}/\kappa_n=a^4`$, width $`a`$ in these units) and the seed.

*Tuning.* *For each $`N`$ and each $`\varepsilon`$ there are $`|\theta_n|\le C_1\eta^2\tau_n`$, $`n_0\le n\le N`$, such that $`A_{n-1}`$ has zero mass at physical time $`\tau_{n-1}`$ for all these $`n`$; the same for both seeds.*
In units of stage $`n`$ the mass is $`\theta_nm_\Phi+O(a^6)\max_{m>n}|\theta_m|+a\int_0^{s_*}\!\int c_\varepsilon A`$, with $`m_\Phi=\int\Phi_j>0`$. By vanishing moments $`\|P_s\Sigma\|_1\le C(1+s)^{-4}`$, so Duhamel and Gronwall give $`\int_0^{s_*}\|A\|_1ds\le C(1+C_1\eta^2a^{1/3}+a^{16/3})e^{C\eta^2a^{1/3}}\le2C`$ for small $`a`$. So the last term is at most $`C'\eta^2a`$ with $`C'`$ independent of $`C_1`$. If $`C_1m_\Phi>2C'`$, the mass has the sign of $`\theta_n`$ on the faces $`\theta_n=\pm C_1\eta^2\tau_n`$ of the box. The masses are continuous in $`\theta`$. The Poincaré–Miranda theorem gives a common zero. The mass is invariant under $`T`$, which exchanges the seeds. $`\square`$

## 5. Linear estimates

*(K) Kernels.* Let $`p_c`$ be the kernel of $`U_s=LU+cU`$ with $`0\le c\le K`$, $`s\le1/K`$. Then

```math
0\le p_c-p\le CKs\,p_s(X-X'),\qquad|D(p_c-p)|\le CK(|X-X'|+\sqrt s)\,p_s(X-X').
```

*Proof.* $`p\le p_c\le e^{Ks}p`$, and Duhamel gives the first bound. For the second, $`|D(p_c-p)|\le CK\int_0^sd\nu\int\frac{|X-Z|}{s-\nu}p_{s-\nu}(X-Z)p_\nu(Z-X')dZ=CK\,p_s\int_0^s\mathbb E\frac{|X-Z_\nu|}{s-\nu}d\nu`$, $`Z_\nu`$ being the Brownian bridge from $`X'`$ to $`X`$. $`X-Z_\nu`$ has mean $`\frac{s-\nu}s(X-X')`$ and variance $`\frac{\nu(s-\nu)}s`$ per coordinate, so the integral is $`\le|X-X'|+C\sqrt s`$. $`\square`$

In stage units $`K=C\eta^2a`$ and $`Ks_*\le C\eta^2a^{1/3}`$ is small.

*Gaussian envelopes.* Fix $`\delta\in(0,1)`$ small, $`C_0`$ large, $`v(s)=(1+\delta)s+C_0`$, $`\gamma_s=\frac1{2\pi v(s)}e^{-r^2/2v(s)}`$. $`C_0`$ is so large that $`|\Sigma|(1+r)^8`$, $`\Phi_j(1+r)^8`$ are $`\le C\gamma_0`$.

*(T) Taylor.* Let $`|\mathsf g|\le\gamma_\nu`$, $`0\le\nu\le s/2`$, $`s\ge1`$. For $`k=1,2`$,

```math
P_{s-\nu}\mathsf g=p_s\int\mathsf g-[k=2]\,Dp_s\cdot\int X'\mathsf g\,dX'+E,\quad|E|+\sqrt s|DE|\le C\Big(\frac{1+\nu}s\Big)^{k/2}\gamma_s .
```

*Proof.* First expand $`p_{s-\nu}(X-X')`$ in $`X'`$ to order $`k`$. The remainder is bounded by $`|X'|^k`$ times $`k`$-th derivatives at $`X-\lambda X'`$, $`\lambda\in[0,1]`$, which are $`\le Cs^{-k/2}`$ times a Gaussian kernel of variance $`(1+d)(s-\nu)`$. The factor $`|X'|^k\gamma_\nu`$ is $`\le C(1+\nu)^{k/2}`$ times a Gaussian density of variance $`(1+d)v(\nu)`$. Convolution gives a Gaussian of variance
$`(1+d)[(s-\nu)+\lambda^2((1+\delta)\nu+C_0)]\le(1+d)(s+\tfrac{\delta s}2+C_0)\le(1+\delta)s+C_0`$, if $`d=\frac{\delta}{4+2C_0}`$; the last step is $`d(s+\frac{\delta s}2+C_0)\le ds(2+C_0)=\frac{\delta s}2`$. The variance is also $`\ge s/2`$, even at $`\lambda=0`$, so the ratio of prefactors is bounded. Second, replacing $`p_{s-\nu}`$ by $`p_s`$ in the main terms costs a factor $`\nu/s`$; in the first-derivative term for $`k=2`$ the additional factor $`((1+\nu)/s)^{1/2}`$ is bounded. As $`\nu/s\le C((1+\nu)/s)^{k/2}`$ for $`k=1,2`$, this is admissible. One more $`X`$-derivative costs $`Cs^{-1/2}`$ throughout. $`\square`$
For $`\nu=0`$ and $`\Sigma`$, whose moments of degree $`\le7`$ vanish, the first part with $`k=8`$ gives $`|P_s\Sigma|+\sqrt s|DP_s\Sigma|\le Cs^{-4}\gamma_s`$.

*(R) Recent part.* If $`|\mathsf g|\le\gamma_\nu`$, $`\nu<s`$ (any sign), then $`|P_{s-\nu}\mathsf g|\le(1+\delta)\gamma_s`$ and $`|DP_{s-\nu}\mathsf g|\le C(s-\nu)^{-1/2}\gamma_s`$.
*Proof.* The variance $`(s-\nu)+v(\nu)`$ lies between $`v(s)/(1+\delta)`$ and $`v(s)`$. For the gradient use $`|Dp_h|\le Ch^{-1/2}p_{(1+\delta)h}`$ (kernels of variance $`(1+\delta)h`$) under the integral sign; then the variance of the convolution is exactly $`(1+\delta)(s-\nu)+v(\nu)=v(s)`$, so nothing is lost by repeated use. $`\square`$

*Lemma A.* For $`n_0\le n\le N`$, in stage units, for $`0\le s\le s_*`$,

```math
|A(s,X)|\le\big[K_1(1+s)^{-4}+K_2\eta^2a(1+s)^{-1/2}\big]\gamma_s(X). \tag{5.1}
```

*Proof.* For $`s\le1`$, (K) gives $`|A|\le C\gamma_s`$, covered by $`K_1`$. Let $`s\ge1`$, $`\mu(\nu)=\int c_\varepsilon A(\nu)\,dX`$, $`\mathsf b=\theta_n\Phi_j+f`$. Since $`\int\Sigma=0`$ and the mass vanishes at $`s_*`$, $`\int\mathsf b=-a\int_0^{s_*}\mu\,d\nu`$. Duhamel's formula, with these masses subtracted and added, is

```math
A(s)=P_s\Sigma+\big[P_s\mathsf b-p_s\!\int\!\mathsf b\big]+a\!\int_0^{s/2}\![P_{s-\nu}(c_\varepsilon A)-\mu p_s]d\nu+a\!\int_{s/2}^sP_{s-\nu}(c_\varepsilon A)d\nu-a\,p_s\!\int_{s/2}^{s_*}\!\mu\,d\nu. \tag{5.2}
```

(The added terms sum to $`p_s[\int\mathsf b+a\int_0^{s/2}\mu]=-ap_s\int_{s/2}^{s_*}\mu`$.) Let $`\Lambda(s)=\sup_X|A|/\gamma_s`$, finite on $`[0,s_*]`$ by (K). Term by term, relative to $`\gamma_s`$:

1. $`\le C(1+s)^{-4}`$.
2. $`\Phi_j`$ is radial, so $`\theta_n\Phi_j`$ contributes $`\le C|\theta_n|/s\le C\eta^2a/s`$. For $`f`$, $`|f|\le Ca^6p_{Ca^2}`$ and (T) with $`k=1`$ give $`\le Ca^6s^{-1/2}\le Ca^{11/3}(1+s)^{-4}`$, because $`s\le a^{-2/3}`$. Terms 1 and $`f`$ fix $`K_1`$; no feedback enters.
3. By (T), $`k=1`$: $`\le C\eta^2as^{-1/2}\int_0^{s/2}(1+\nu)^{1/2}\Lambda\,d\nu`$.
4. By (R): $`\le C\eta^2a\,s\sup_{[s/2,s]}\Lambda`$.
5. $`\le C\eta^2a\int_{s/2}^{s_*}\Lambda\,d\nu`$.

Let $`Y`$ be the least number with $`\Lambda\le K_1(1+s)^{-4}+Y\eta^2a(1+s)^{-1/2}`$. The $`K_1`$ part contributes to 3–5 at most $`CK_1\eta^2a\,s^{-1/2}`$, since $`\int(1+\nu)^{-7/2}d\nu<\infty`$. The remaining part contributes at most $`CY\eta^2a\cdot\eta^2a\,[s+\sqrt{s\,s_*}]\,s^{-1/2}`$, and $`a[s+\sqrt{ss_*}]\le2a^{1/3}`$. So $`Y\le C(1+K_1)+C\eta^2a^{1/3}Y`$, and $`Y\le K_2:=2C(1+K_1)+1`$ for small $`a`$. The large constant of the early term sits in $`K_2`$ and is not absorbed. $`\square`$

By Gaussian integration $`\int|y|\gamma_s\le C(1+s)^{1/2}`$, so for $`1\le S'\le s_*`$

```math
\int_0^{s_*}\!\!\int|y||A|\,dXds\le C,\qquad\int_{S'}^{s_*}\!\!\int|y||A|\,dXds\le C(S'^{-5/2}+a^{1/3}). \tag{5.3}
```

*Lemma B (what a stage hands on).* Let $`n_0\le n<N`$ and use the units of stage $`n+1`$, $`a=\tau_{n+1}`$. So $`A=A_n/\kappa_{n+1}`$. Let $`\mathsf d=\int yA(s_*)dX`$ satisfy

```math
a^{1+5\sigma+0.001}\le|\mathsf d|\le a^{1+5\sigma-0.001}. \tag{5.4}
```

Then for $`a^{-2/3+0.02}\le s\le s_*=a^{-2/3}`$

```math
A=\mathsf d\,\frac ysp_s+E,\qquad|E|+\sqrt s|DE|\le a^{0.19}|\mathsf d|s^{-1/2}\gamma_s. \tag{5.5}
```

*Proof.* Use (5.2), now with (T), $`k=2`$, in term 3 and for $`\mathsf b`$. First moments in $`z`$ vanish by evenness, and the sum of the $`y`$-moments that appear is $`\mathsf d-a\int_{s/2}^{s_*}\int yc_\varepsilon A`$; the coefficient of $`-\partial_yp_s=\frac ysp_s`$ is therefore $`\mathsf d`$ up to that integral. The errors, relative to $`\gamma_s`$, are by Lemma A at most $`C`$ times: free part $`s^{-4}`$; second moments $`a/s`$ and $`a\int_0^{s/2}\frac{1+\nu}s\Lambda\le C(a/s+a^2\sqrt s)`$; recent part $`a(s^{-3}+a\sqrt s)`$; mass between $`s/2`$ and $`s_*`$: $`a(s^{-3}+as_*^{1/2})`$; change of the dipole $`s^{-1/2}a(s^{-5/2}+as_*)`$; finer terms $`a^6`$. Divided by $`|\mathsf d|s^{-1/2}`$, with the least favourable end of the $`s`$-interval and of (5.4), these are $`a`$ to the powers

| free | second moments | $`a^2\sqrt s`$ terms | late mass | dipole change | finer terms |
|---|---|---|---|---|---|
| 1.133 | 0.193 | 0.203 | 0.203 | 0.203 | 4.53 |

(terms not listed are smaller). All exceed 0.19, which absorbs constants for small $`a`$. The gradient bound is the same, by the gradient parts of (T) and (R), using $`\int_{s/2}^s(s-\nu)^{-1/2}d\nu\le C\sqrt s`$. $`\square`$

*The seed ($`n=N`$).* Here $`A_N`$ evolves from the seed alone and no tuning is used. Let $`t=\tau_{N+1}`$ and let $`\nu`$ be physical time. The free solution is $`D_N\frac{y}{\nu+t}p_{\nu+t}`$, and $`|\cdot|\le CD_N(\nu+t)^{-1/2}\mathsf G_\nu`$, $`\mathsf G_\nu`$ the Gaussian density of variance $`(1+\delta)(\nu+t)`$. In Duhamel's formula with this envelope the correction is at most $`C\eta^2\int_0^\nu(\nu'+t)^{-1/2}d\nu'\le2C\eta^2\nu(\nu+t)^{-1/2}`$ times $`D_N\mathsf G_\nu`$, so the envelope persists for small $`\eta^2\nu`$ and the relative error is $`O(\eta^2\nu)`$. For gradients use $`\int_0^\nu(\nu-\nu')^{-1/2}(\nu'+t)^{-1/2}d\nu'\le\pi`$: for $`\nu\ge t`$ the error relative to the gradient scale $`D_N\nu^{-1}`$ is again $`O(\eta^2\nu)`$. Replacing the width $`\nu+t`$ by $`\nu`$ costs $`O(t/\nu)`$ with slight Gaussian slack. For $`\tau_N^{1.06}\le\nu\le\tau_N`$ both errors are powers of $`t`$ larger than $`0.19`$. So (5.5) holds for $`n=N`$, with $`\mathsf d=\pm t^{1+5\sigma}`$ from the initial moment $`D_N`$ in (4.4).

*In the units of the next stage.* Let now $`a=\tau_n`$ (stage $`n`$; the fine stage had $`\tau_{n+1}=a^3`$). Let $`D_n=\int yA_n\,dx`$ at time $`\tau_n`$ ($`D_N`$ = seed moment, with its sign) and

```math
m=\frac{D_n}{\kappa_n\tau_n^{3/2}},\qquad w=m\frac ysp_s,\qquad s_b:=a^{0.06}.
```

Let $`\alpha`$ be the part of $`A`$ evolving from $`f`$, that is $`\alpha=A_n/\kappa_n`$. Own time $`a^{3(-2/3+0.02)}`$ of the fine stage is $`s=s_b`$ here, and $`0.19\cdot3=0.57`$. With a slightly wider Gaussian $`\Gamma_s=e^{-r^2/2(1+2\delta)s}`$ (the constant $`C_0`$ becomes $`C_0a^2\ll\delta s_b`$),

```math
|D(\alpha-w)|+s^{-1/2}|\alpha-w|\le a^{0.5}|m|s^{-2}\Gamma_s\qquad(s_b\le s\le1). \tag{5.6}
```

At all times $`0\le s\le s_*`$, (K) applied to $`f`$ gives, with the free gradient falling on $`Df`$ and the kernel error on $`f`$,

```math
|\alpha|+|D\alpha|\le Ca^3e^{-r^2/C(a^2+s)}\ (s\le1),\qquad|\alpha|+|D\alpha|\le Ca^3\ (s\ge1). \tag{5.7}
```

(For $`s\ge 1`$ the kernel error is $`\le Ca\sqrt s\,\|f\|_1/s`$.)

## 6. The stage lemma

*Lemma C.* Let (5.4) hold for stage $`n+1`$ (for $`n=N`$: the seed), and let $`\ell=(|m|/c_\Sigma)^{1/(2j+3)}`$. Then

```math
D_{n-1}=\operatorname{sgn}(D_n)\,\eta^2\kappa_n\tau_n^{5/2}\,C_j\,\ell^5\,(1+o(1)),
```

with $`o(1)\to0`$ as $`n\to\infty`$, uniformly in $`N`$ and in the parameters. If $`\tau_{n_0}`$ is small enough (depending on $`\eta`$), (5.4) holds for stage $`n`$ as well.

*The last claim.* $`m=\mathsf d\,\kappa_{n+1}\tau_{n+1}^{3/2}/(\kappa_n\tau_n^{3/2})=\mathsf d\,a^7`$. With $`\mathsf d=a^{3(1+5\sigma)+3d}`$, $`|d|\le0.001`$, $`|m|=a^{10+15\sigma+3d}`$ and $`\ell^5=\mathrm{const}\cdot a^{5(10+15\sigma+3d)/403}`$. By (3.1), $`10+15\sigma=403\sigma`$, so $`\ell^5=\mathrm{const}\cdot a^{5\sigma+15d/403}`$. The deviation contracts by $`15/403`$, and constants, including $`\eta^2`$, are absorbed for small $`a`$. So (5.4) passes from stage to stage with the same sign, starting from the seed. We record

```math
0.12882<\text{exponent of }\ell^5<0.12891,\qquad\text{exponent of }\ell<0.02579. \tag{6.0}
```

By reflection let $`D_n>0`$. An error is *admissible* if it is $`O(a^{e}\log^C)`$ with $`e>0.12891`$, hence $`o(\ell^5)`$.

### 6.1 Reduction

$`D_{n-1}/(\kappa_n\tau_n^{3/2})=\int yA(s_*)=O(a^{10})+a\int_0^{s_*}\!\int yc_\varepsilon A`$, the first term being the initial $`y`$-moment, which only the seed has. We must show $`\int\!\int yc_\varepsilon A=\eta^2\ell^5(C_j+o(1))`$.

- *Replacing $`c_\varepsilon`$ by $`\eta^2F_\varepsilon(V)`$.* By (4.3) the error in $`|x|\le\frac12`$ is $`\le C\eta^2a\int s\int|y||A|\le C(a+a^{1/3})`$, by (5.1). For $`|x|>\frac12`$, that is $`r>\frac12a^{-1/2}`$, $`A`$ is $`O(e^{-ca^{-1/3}})`$ by (5.1).
- *The odd part of $`A`$.* On the half-plane $`y>0`$ an odd function evolves by the kernel $`p_s(X-X')-p_s(X-TX')\ge0`$, which preserves $`\int_{y>0}y(\cdot)`$. So $`\int|y||P_s\mathsf g|\le\int|y||\mathsf g|`$ for odd $`\mathsf g`$. Only the seed is odd at $`s=0`$. Duhamel for $`A_o`$ and (5.3) give $`\int|y||A_o|(s)\le O(a^{10})+a\int_0^s\int|y||c_\varepsilon A|\le C\eta^2a+O(a^{10})`$, and after integration over $`s\le s_*`$ against the even part of $`c_\varepsilon`$ the contribution is $`O(a^{1/3})`$.

What remains is $`\eta^2\mathcal J`$,

```math
\mathcal J=\int_0^{s_*}\!ds\int_{y>0}y\,[F_\varepsilon(V(X))-F_\varepsilon(V(TX))]\,A_e\,dX,
```

$`V`$ in stage units, $`\varepsilon`$ replaced by $`\varepsilon\,\tau_n^{1/2}/\kappa_n`$, a constant. Let $`r_a=a^{-1/6}\sqrt{1+s}`$. By (5.1) the region $`r>r_a`$ contributes $`O(e^{-ca^{-1/3}})`$. *All comparisons of gradients below are made for $`r\le r_a`$ only.*

### 6.2 The field near the plateau, $`s\le1`$

As $`V`$ may be computed with $`M-k_nH`$, let $`M-k_nH=\kappa_n(\alpha-\beta+\mathcal B)`$, where $`\beta`$ evolves from $`(1-\Sigma)+\theta_n(1-\Phi_j)`$ and $`\mathcal B`$ from

```math
\mathcal B(0)=\sum_{m<n}\frac{\kappa_m}{\kappa_n}\big[\Sigma+\theta_m\Phi_j-(1+\theta_m)\big]\big(\sqrt{a/\tau_m}\,X\big).
```

The $`m`$-th term is $`O((a/\tau_m)^{j-2}r^{2j})`$ for all $`r`$, so $`|\mathcal B(0)|\le Ca^{\frac23\cdot198}r^{2j}=Ca^{132}r^{2j}`$, and the radial derivative divided by $`r`$ is $`O(a^{132}r^{2j-2})`$.

*Heat flow of radial functions.* If $`E(s,r)`$ is a radial solution of the heat equation in $`\mathbb R^2`$, then $`\frac1r\partial_rE`$ is a radial solution of the heat equation in $`\mathbb R^4`$ (differentiate and divide by $`r`$). So if $`\frac1r|\partial_rE(0)|\le Kr^{2i}`$, then $`|DP_sE(0)|\le CKr(r^2+s)^i`$. Therefore, for all $`0\le s\le1`$, including $`s=0`$,

- $`DP_s(1-\Sigma)=c_\Sigma DQ+O(r(r^2+s)^j)`$;
- $`\theta_nDP_s(1-\Phi_j)=O(ar(r^2+s)^{j-1})`$ and $`DP_s\mathcal B(0)=O(a^{132}r(r^2+s)^{j-1})`$;
- by (K): $`|D(\beta-P_s\beta(0))|+|D(\mathcal B-P_s\mathcal B(0))|\le Ca\sqrt s(r^2+s)^j`$;
- $`V=HDU-UDH`$ with $`U=\alpha-\beta+\mathcal B`$, so by (4.2) $`|V-DU|\le Ca[\,|D\alpha|+|\alpha|+r(r^2+s)^{j-1}+\sqrt s(r^2+s)^j\,]`$.

With $`\beta_0=P_s(1-\Sigma)`$ we get, for $`r\le r_a`$, $`s\le1`$,

```math
V=D\alpha-D\beta_0+R,\quad|R|\le Ca(|D\alpha|+|\alpha|)+Car(r^2+s)^{j-1}+Ca\sqrt s(r^2+s)^j. \tag{6.1}
```

There are small constants $`r_1,s_1`$ with $`|D\beta_0|\ge cr(r^2+s)^{j-1}`$ for $`r\le r_1`$, $`s\le s_1`$. $`D\beta_0`$ is a radial field, so $`(D\beta_0)^T=D\beta_0`$: it belongs to $`V'_e`$.

### 6.3 Region R0: $`s\le s_b=a^{0.06}`$, $`r\le r_1`$

Let $`\Omega_s=\lbrace r^2\le C_2(a^2+s)\log\rbrace `$. As $`|A_e|\le C`$, its contribution is at most $`C\int_0^{s_b}((a^2+s)\log)^{3/2}ds\le Ca^{0.15}\log^{3/2}`$, admissible. Outside $`\Omega_s`$ choose $`C_2`$ so large that $`|\alpha|+|D\alpha|\le a^{500}`$ by (5.7). There $`r\ge a`$, so $`|D\beta_0|\ge cr^{399}\ge ca^{399}`$. By (2.2) and (6.1) the paired difference is at most $`C[a^{100}+a+a\sqrt s(r^2+s)/r]`$. The integral is $`O(a)`$.

### 6.4 Region R1: $`s_b\le s\le s_1`$, $`r\le r_1`$

By (5.6), $`|D\alpha|+|\alpha|\le Cms^{-2}\Gamma_s`$, and the even part of $`D\alpha`$ is at most $`a^{0.5}ms^{-2}\Gamma_s`$. From (6.1), $`|V'_o|\le C\mathcal E`$ and $`|V'_e|\ge cr(r^2+s)^{j-1}-C\mathcal E`$ with $`\mathcal E=ms^{-2}\Gamma_s+ar(r^2+s)^{j-1}+a\sqrt s(r^2+s)^j`$. By (2.2) (trivially if $`C\mathcal E`$ exceeds half the main term)

```math
|\text{paired difference}|\le C\min\Big(1,\frac{ms^{-2}\Gamma_s}{r(r^2+s)^{j-1}}\Big)+Ca+Ca\frac{\sqrt s(r^2+s)}r. \tag{6.2}
```

The last two terms contribute $`O(a)`$. Put $`s=\ell^2s'`$, $`X=\ell X'`$. As $`m=c_\Sigma\ell^{2j+3}`$, the first term is at most $`Cg(s',X')`$ of (2.3), and $`y\,dX\,ds=\ell^5y'dX'ds'`$. By (6.0), $`s_b/\ell^2\to0`$. At fixed $`(s',X')`$

```math
\frac{V}{c_\Sigma\ell^{2j-1}}\longrightarrow D(w_1-Q)(s',X'),
```

by (5.6) and (6.1). The limit is real-analytic and not identically zero, so it vanishes only on a null set. $`A_e\to1`$ pointwise and boundedly, by $`A=\alpha+\kappa_n^{-1}(\text{evolution of }\kappa_n(\Sigma+\theta_n\Phi_j))`$ and (5.6).

*Choice of $`\varepsilon_N`$.* In physical units $`V`$ has size $`\kappa_n\tau_n^{-1/2}c_\Sigma\ell^{2j-1}`$ here. Take $`\varepsilon_N`$ to be $`2^{-N}`$ times the least such number over $`n_0\le n\le N`$, computed with the *lower end* of the window for $`\ell`$ given by (5.4). This number is known before the tuning, so there is no circularity. Then $`F_{\varepsilon}(V)`$ converges to $`F`$ of the limit wherever that is nonzero.

Clip the paired difference at $`Cg`$; the excess is bounded by the last two terms in (6.2), of scaled size $`O(a/\ell^5)\to0`$. Dominated convergence, along any sequence of stages and approximations with $`n\to\infty`$, shows that R1 contributes $`\ell^5(C_j+o(1))`$.

### 6.5 The radial derivative $`f_\Sigma=\partial_rP_s\Sigma`$

(Z0) With $`b=\frac s{x+s}`$: $`\displaystyle-\partial_uP_s[\Phi_j(\cdot/x)]=e^{-u/(x+s)}\sum_{l=0}^{j-1}\binom j{l+1}b^{j-1-l}\frac{x^{l+1}}{(x+s)^{2l+2}}\frac{u^l}{l!}`$.
*Proof.* From the generating function $`\sum_k\lambda^ke^{-u/x}(u/x)^k/k!=e^{-(1-\lambda)u/x}`$ and the evolution of Gaussians, $`P_s`$ of the $`k`$-th term is $`\sum_{l\le k}\binom kl\frac{x^{l+1}s^{k-l}}{(x+s)^{k+l+1}}\frac{u^l}{l!}e^{-u/(x+s)}`$. Sum over $`k<j`$, differentiate, and use $`(1-b)\sum_{k=l+1}^{j-1}\binom k{l+1}b^{k-l-1}=\sum_{k=l}^{j-1}\binom klb^{k-l}-\binom j{l+1}b^{j-1-l}`$. $`\square`$

(Z1) *For $`s\ge0`$, $`f_\Sigma/r`$ has exactly four zeros in $`r>0`$, all simple; for $`s>0`$ it is nonzero at $`r=0`$.*

*At most four.* At $`s=0`$, $`f_\Sigma/r=\partial_u\Sigma=-\frac{u^{j-1}}{(j-1)!}\sum a_ix_i^{-j}e^{-u/x_i}`$. An exponential sum with five terms has at most four real zeros with multiplicity. Let $`s>0`$, $`\phi=f_\Sigma/r`$, $`\phi_0=\phi|_{s=0}`$. As $`\phi`$ evolves by the four-dimensional radial heat flow, with $`\mathsf v=r'^2/2`$,

```math
e^{u/s}\phi(s,u)=\mathrm{const}(s)\int_0^\infty\mathcal K(u,\mathsf v)\,\phi_0(\mathsf v)\,\mathsf ve^{-\mathsf v/s}d\mathsf v,\qquad\mathcal K=\sum_{k\ge0}c_ku^k\mathsf v^k,\ c_k=\frac{s^{-2k}}{k!(k+1)!}>0 .
```

Let $`\phi_0`$ change sign exactly at $`\mathsf v_1<\dots<\mathsf v_\mu`$ in $`(0,\infty)`$ and suppose $`\phi(s,\cdot)`$ had $`\mu+1`$ zeros in $`u\ge0`$, counted with multiplicity. Zeros $`u_i`$ with multiplicities give $`\mu+1`$ functionals $`\mathcal R_i(\mathsf v)=\partial_u^{h_i}\mathcal K(u_i,\mathsf v)`$, each with $`\int\mathcal R_i\phi_0\mathsf ve^{-\mathsf v/s}d\mathsf v=0`$. For ordered $`\mathsf v_0'<\dots<\mathsf v'_\mu`$, the Cauchy–Binet formula, applied to the partial sums and passed to the limit, gives

```math
\det[\mathcal R_i(\mathsf v'_l)]=\sum_{k_0<\dots<k_\mu}\prod c_{k_p}\cdot\det[\partial_u^{h_i}u^{k_p}|_{u_i}]\cdot\det[\mathsf v_l'^{\,k_p}].
```

The last factor is a generalized Vandermonde determinant, positive. The middle factor is a confluent one, non-negative as a limit of such determinants, and positive for $`(k_p)=(0,1,\dots,\mu)`$ (Hermite interpolation), also when some $`u_i=0`$. So the determinant is positive. Hence $`\mathcal D(\mathsf v)=\det[\mathcal R_i(\mathsf v),\mathcal R_i(\mathsf v_1),\dots,\mathcal R_i(\mathsf v_\mu)]`$, a linear combination of the $`\mathcal R_i`$, vanishes exactly at $`\mathsf v_1,\dots,\mathsf v_\mu`$ and changes sign at each. So $`\mathcal D\phi_0`$ has one sign and is not identically zero, contradicting $`\int\mathcal D\phi_0\mathsf ve^{-\mathsf v/s}=0`$. Thus there are at most $`\mu\le4`$ zeros, counted with multiplicity and including $`u=0`$.

*At least four sign changes.* The heat flow preserves the vanishing of the radial moments of order $`0,2,4,6`$. Integration by parts gives $`\int_0^\infty r^{2k+3}\phi\,dr=\int r^{2k+2}\partial_rP_s\Sigma\,dr=0`$, $`k=0,\dots,3`$. With fewer than four sign changes, a polynomial in $`r^2`$ of degree $`\le3`$ would match all signs of $`\phi`$, a contradiction. So there are four sign changes in $`r>0`$. They exhaust the count, so the zeros are simple and none is at $`r=0`$ for $`s>0`$. $`\square`$

(Z2) Let $`\mathsf z=r/\sqrt s`$, $`Z_0=5`$. By the vanishing moments, with $`\psi(\mathsf z)=\frac{d}{d\mathsf z}\Delta^4p_1`$ and $`b_\Sigma\ne0`$,

```math
f_\Sigma(s,\sqrt s\,\mathsf z)=b_\Sigma s^{-11/2}[\psi(\mathsf z)+O(s^{-1})]\quad\text{in }C^1([0,Z_0]).
```

This is the Taylor expansion of the heat kernel, differentiated twice in $`\mathsf z`$. The eighth moment gives $`s^{-5}`$ for the value, a derivative in $`r`$ costs $`s^{-1/2}`$, and the next even order costs $`s^{-1}`$. $`\psi/\mathsf z`$ is a nonzero multiple of $`L_4^{(1)}(\mathsf z^2/2)e^{-\mathsf z^2/2}`$, where $`24L_4^{(1)}(x)=x^4-20x^3+120x^2-240x+120`$. Its positive zeros, $`\mathsf z=1.2193,\ 2.2679,\ 3.3856,\ 4.6806`$ to four decimals, are simple and below $`Z_0`$. So for $`s\ge S`$ ($`S`$ a large constant), with $`\mathcal Z_s`$ the set consisting of $`0`$ and the four zeros,

```math
|f_\Sigma|\ge cs^{-11/2}\operatorname{dist}(\mathsf z,\mathcal Z_s)\quad(\mathsf z\le Z_0).
```

By (Z1) there is no zero with $`\mathsf z>Z_0`$.

(Z3) $`\ |f_\Sigma/r|\ge cs^{-6}e^{-\mathsf z^2/2}`$ *for $`\mathsf z\ge Z_0`$, $`s\ge S`$.*
*Proof.* Since $`a_5>0`$ and the widest term dominates at infinity, (Z0) shows $`f_\Sigma/r<0`$ in the far field, hence on all of $`\lbrace \mathsf z\ge Z_0,s\ge S\rbrace `$. So $`\phi_-:=-f_\Sigma/r>0`$ there, and it solves the heat equation in $`\mathbb R^4`$. Let $`\varpi=s^{-6}e^{-r^2/2s}`$. As $`s^{-2}e^{-r^2/2s}`$ solves the heat equation in $`\mathbb R^4`$, $`\varpi_s-\frac12\Delta_4\varpi=-\frac4s\varpi\le0`$. On $`r=Z_0\sqrt s`$, (Z2) divided by $`r`$ gives $`\phi_-\ge cs^{-6}\ge c\varpi`$. At $`s=S`$, $`\phi_-`$ is positive on $`r\ge Z_0\sqrt S`$ and decays like $`r^{2j-2}e^{-r^2/2(x_5+S)}`$, more slowly than $`\varpi`$; so $`\phi_-\ge c\varpi`$. On $`S\le s\le\bar T`$, for any $`\bar T<\infty`$, $`\varpi\to0`$ uniformly as $`r\to\infty`$. The comparison principle on $`\lbrace Z_0\sqrt s\le r\le\bar R\rbrace `$ with an additive error tending to zero as $`\bar R\to\infty`$ gives $`\phi_-\ge c\varpi`$, that is $`-f_\Sigma/r\ge c\varpi`$, with $`c`$ independent of $`\bar T`$. $`\square`$

(Z4) For $`s\le S`$ there is $`R_S`$ with $`|f_\Sigma|\ge ce^{-r^2/2(x_5+s)}`$ for $`r\ge R_S`$, and $`|P_s\Sigma|\le C(1+r)^Ce^{-r^2/2(x_5+s)}`$ for all $`r`$. This follows from (Z0) and the formula in its proof: for the width $`x_5`$ the coefficient of $`u^{j-1}`$ is bounded below on $`0\le s\le S`$, and the other widths are smaller by $`e^{-cr^2}`$.

### 6.6 Regions R2, R3, R4

Now compute $`V`$ from $`M-k_{n-1}H=\kappa_n(A+\mathcal B)`$. $`V`$ is the same vector.

*R2: $`s\le S`$, outside $`\lbrace r\le r_1,s\le s_1\rbrace `$, $`r\le r_a`$.* Here $`|\mathcal B|+|D\mathcal B|\le Ca^{132}(1+r^2+s)^{200}\le Ca^{60}`$. By (K), $`|\theta_n|\le Ca`$, (4.2), and (5.7) (either $`r\ge r_1`$ and $`D\alpha`$ is $`O(a^3)`$, or $`s\ge s_1`$ and likewise), $`V=DP_s\Sigma+R'`$ with $`|R'|\le Ca`$. $`DP_s\Sigma`$ is a radial field. So $`|V'_o|\le Ca`$, $`|V'_e|\ge|f_\Sigma|-Ca`$, and the paired difference is $`\le C\min(1,a/|f_\Sigma|)`$.

- $`r\le R_S`$. By (Z1) and compactness, $`|f_\Sigma|\ge c`$ times the distance in $`r`$ to its zeros (the point $`r=0`$ occurs only for $`s\ge s_1`$, where $`|f_\Sigma|\ge cr`$). Contribution $`O(a\log)`$.
- $`R_S\le r\le r_*(s)`$, $`r_*^2=(x_5+s)\log`$. By (Z4) $`|f_\Sigma|\ge ca^{1/2}`$; contribution $`O(a^{1/2})`$.
- $`r\ge r_*`$. Here use only the weight: $`\int_{r>r_*}|y||P_s\Sigma|\le Ca^{1/2}\log^C`$ by (Z4), and $`\int|y||A-P_s\Sigma|\le Ca`$ by (K) and (4.5).

Total $`O(a^{1/2}\log^C)`$, admissible.

*R3: $`S\le s\le S':=a^{-0.06}`$.* By (K), $`|A-P_s\Sigma|\le Cas`$ and $`|D(A-P_s\Sigma)|\le Cas`$. For $`\mathsf z^2\le0.4\log`$ we have $`r\le r_a`$ and $`\mathcal B,D\mathcal B=O(a^{100})`$. So $`V=DP_s\Sigma+R'`$, $`|R'|\le Cas`$. Use $`|A_e|\le C`$, $`|y|\le\sqrt s\,\mathsf z`$, $`dX=s\,\mathsf z\,d\mathsf zd\vartheta`$.

- $`\mathsf z\le Z_0`$: by (Z2) the paired difference is $`\le C\min(1,as^{13/2}/\operatorname{dist}(\mathsf z,\mathcal Z_s))`$. Contribution $`\le C\int^{S'}as^{8}\log\,ds\le Ca^{1-0.54}\log`$.
- $`\mathsf z\ge Z_0`$, $`\mathsf z^2\le0.4\log`$: by (Z3) it is $`\le Cas^{13/2}e^{\mathsf z^2/2}\le Ca^{0.8}s^{13/2}`$. Contribution $`\le Ca^{0.8-0.54}\log^C=Ca^{0.26}\log^C`$.
- $`\mathsf z^2\ge0.4\log`$: weight by (5.1). The $`K_1`$ part gives $`\le C\int s^{1/2-4}ds\cdot a^{\frac{0.4}{2(1+\delta)+2C_0/S}}\log^C\le Ca^{0.19}`$, with $`\delta`$ small and then $`S`$ large. The rest gives $`\le CaS'`$.

All are admissible.

*R4: $`S'\le s\le s_*`$.* By (5.3) and $`|F_\varepsilon|\le1`$: $`\le C(a^{0.15}+a^{1/3})`$, admissible since $`0.15>0.12891`$.

Altogether $`\mathcal J=\ell^5(C_j+o(1))`$, which proves Lemma C. $`\square`$

### 6.7 Order of choices

$`j`$ and $`x_i`$; $`\delta`$, $`C_0`$; $`r_1,s_1`$; $`S,R_S`$; $`C_1`$; $`\eta\le\eta_0`$, fixed; $`C_2`$; then $`\tau_{n_0}`$ small depending on all these; then $`N`$; then $`\varepsilon_N`$; then $`\theta^{(N)}`$ by the tuning. Uniformity is claimed in $`N`$ and $`\theta`$, not as $`\eta\to0`$.

## 7. The limit: two solutions

By Lemma C with $`n=n_0`$, where $`k_{n_0-1}=0`$ and $`A_{n_0-1}=M`$, the approximate solutions with the $`+`$ seed satisfy

```math
\int yM(s^\circ,x)\,dx\ge D^\circ>0,\qquad s^\circ=\tau_{n_0}^{1/3}<1,
```

with $`D^\circ`$ independent of $`N`$ (use the lower end of (5.4) for stage $`n_0`$).

*Compactness.* Along a subsequence $`\theta^{(N)}_n\to\theta_n`$ for every $`n`$. The initial data converge in $`C^3`$ to those given by one $`g^0`$, the same for both seeds. $`\mathcal N`$ satisfies the energy estimate, $`H\ge1`$ and $`DH`$ is bounded, so $`Dq`$ is bounded in $`L^2\cap L^\infty`$ and $`c_\varepsilon\le\frac18|Dq|^2`$ is bounded in $`L^2\cap L^\infty`$ of $`(0,1)\times\mathbb R^2`$. Maximal regularity bounds $`H-1,M,\mathcal N`$ in $`W^{1,2}_p`$ for $`2\le p<\infty`$. With $`p>4`$ gradients converge locally uniformly along a subsequence, also up to $`s=0`$, and $`c_\varepsilon\to c^*`$ weakly-*. The limits solve (1.1) with $`c^*`$. By (K) $`M`$ has uniform Gaussian tails, so $`\int yM(s^\circ)\ge D^\circ`$ in the limit.

*Identification of $`c^*`$.* In the limit $`S_s=LS-DG\cdot DS`$ with $`DG`$ bounded and $`D^2G\in L^4`$. Let $`u=DS`$. Then $`|(\partial_s-L)u|\le|DG||Du|+|D^2G||u|`$. The right side is in $`L^2`$ since $`DS\in L^4`$ and $`D^2S\in L^2`$, and the initial value $`Dg^0`$ is regular, so $`u\in W^{1,2}_2`$. These are the hypotheses (39), (40) of [ESX, Theorem 7.2], with the identity as diffusion matrix. That theorem says: if $`u=0`$ on a set of positive measure, then $`u\equiv0`$. As $`Dg^0\not\equiv0`$, $`DS\ne0`$ a.e. At such points $`V\to H^2DS\ne0`$, so $`c_{\varepsilon_N}\to\frac18|Dq-\Pi Dq|^2`$. Hence $`c^*=c`$ a.e., and the limit $`(S,q,G)`$ solves the system of Section 1 with bounded gradients and $`DS\neq0`$ a.e.

*The price is not even in $`y`$.* Suppose $`S(s,\cdot)`$ were even in $`y`$ for all $`s`$. Consider the equations for $`(H,\mathcal N)`$ with $`\Pi=\Pi_{DS}`$ regarded as given. $`c=\frac18|(1-\Pi)D(\mathcal N/H)|^2`$ is a Lipschitz function of $`(H,\mathcal N,DH,D\mathcal N)`$ on bounded sets with $`H\ge1`$, uniformly in $`(s,x)`$. For two solutions with the same data, the heat kernel estimates bound the $`C^1_b`$ norm of the difference on a time interval of length $`\lambda`$ by $`C(\lambda+\sqrt\lambda)`$ times itself. So the solution is unique, step by step. The reflected pair $`(H\circ T,-\mathcal N\circ T)`$ solves the same problem, because $`S\circ T=S`$. So $`H`$ is even, $`M=HS`$ is even, and $`\int yM(s^\circ)=0`$, a contradiction.

*Two solutions.* The reflection $`(S\circ T,-q\circ T,G\circ T)`$ solves the same system with the same data and has $`S\circ T\ne S`$ at some time $`s\in(0,1)`$, on an open set by continuity.

## 8. They are Radner equilibria

Let $`S,G,q`$ be one of the two solutions, $`X_t=W_t`$, $`s=1-t`$. Set $`S_t=S(1-t,W_t)`$, $`\zeta=DS`$, $`R^{1,2}=G-S\pm\frac q2`$, $`\gamma^i=DR^i`$, evaluated at $`(1-t,W_t)`$. Section 1 and Itô's formula give the BSDE system (8) of [ESX] with terminal values $`\xi=g^0(W_1)`$, $`E^i=g^i(W_1)`$. The positions (9) are

```math
\theta^{1,2}=1\mp\frac{Dq\cdot DS}{2|DS|^2}\ \text{ if }DS\ne0,\qquad\theta^{1,2}=1\ \text{ otherwise.}
```

They are predictable and clear the market: $`\frac12(\theta^1+\theta^2)=1`$. They may be unbounded, but $`\theta^i\zeta=DS\mp\frac12\Pi Dq`$ is bounded, and so are $`\zeta`$ and $`\gamma^i`$. So the exponentials $`Z^i=\mathcal E(-(\gamma^i+\theta^i\zeta)\cdot W)`$ are true martingales with all moments. Under the corresponding measures $`S`$ and $`\theta^i\cdot S`$ have zero drift and bounded diffusion coefficients, so they are martingales, that is $`Z^iS`$ and $`Z^i(\theta^i\cdot S)`$ are $`\mathbb P`$-martingales. By [ESX, Theorem 3.1] $`(\theta,S)`$ is a Radner equilibrium in the sense of Definition 2.1. The volatility $`\zeta`$ is nonzero $`dt\times d\mathbb P`$-a.e., because $`W_t`$ has a density for $`t>0`$.

The two price functions differ on an open set of $`(t,x)`$, $`0<t<1`$. $`W`$ visits it with positive probability for a set of times of positive measure, so the price processes are distinct. This proves the Theorem. $`\blacksquare`$

## 9. Relation to known uniqueness results

- [ESX, Remark 5.3] notes that volatility bounded away from zero would give uniqueness. Here it is nonzero almost everywhere; no positive lower bound is claimed.
- C. Kardaras, H. Xing and G. Žitković ([arXiv:1505.07224v2](https://arxiv.org/abs/1505.07224v2)) prove uniqueness under a smallness condition when the Brownian motion driving the traded asset is prescribed. Here the direction $`DS/|DS|`$ is endogenous and differs between the two solutions. There is no conflict, although $`\eta`$ is small.

## 10. Later work screened (27 December 2026)

The question was whether a later work settles the uniqueness question. None found. This is a record of a search, not a claim of priority.

- *Versions.* arXiv:2008.03500 is at v3 (6 May 2021), arXiv:1505.07224 at v2 (4 February 2017). Crossref shows no correction of the journal article. The journal text was not compared with v3.
- *Citing works.* Semantic Scholar lists 12. OpenAlex counts 14 and Crossref 7. The OpenAlex list itself could not be retrieved (request limit), so up to two or more citing items may be missing here.
- *Full text searched by keyword* (the paper's authors, non-uniqueness, multiple equilibria, open question; not read in full): arXiv 2010.09285v1, 2108.00973v2, 2206.12399v1, 2408.03134v5, 2504.18009v1, 2605.25392v1, 2606.27640v1, 2609.07909v1, 2610.02106v1, 2612.14250v1. Those that mention the paper cite it as background; none was seen to address its uniqueness question.
- *Not screened beyond bibliographic data:* Constantinou, Czichowsky, Herdegen, Martins, "A stability result for quadratic BSDEs with BMO growth at the origin" (doi 10.1016/j.spa.2026.105127; no abstract or free text found), and "Welfare implications of noise traders" (2021; no identifier).
- *Searches.* arXiv listings for "Radner equilibrium", "Radner equilibria" and incomplete market with quadratic BSDE (titles, newest first); several web searches on uniqueness, non-uniqueness and multiple equilibria in this model.

Google Scholar, MathSciNet, zbMATH and SSRN were not searched.
