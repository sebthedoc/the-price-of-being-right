> Priority note (30 December 2026). The positive definite case was proved before by Anthropelos and Kardaras, arXiv:1802.09954 (Journal of Economic Theory 215, 2024), Theorem 1.5. We do not claim it.

# Many connected exchanges: at most one set of positive definite price impacts

The question comes from Semyon Malamud and Marzena Rostek, Decentralized Exchange, American Economic Review 107(11), 2017, footnote 18 on page 3335. The file `Main.lean` proves both theorems below. For the first it takes a slightly different way, which is described at the end.

## Setting

There are finitely many traders $i\in I$ and finitely many *places* $k\in K$. A place is an asset in an exchange, so the same asset in two exchanges gives two places. Trader $i$ can trade at the places $N(i)\subseteq K$. For a vector $z$ on $K$ let $z_i$ be its part on $N(i)$. For a vector $w$ on $N(i)$ let $E_iw$ be the vector on $K$ that is $w$ on $N(i)$ and $0$ elsewhere. So $z\cdot E_iw=z_i\cdot w$.

Trader $i$ has the aversion to risk $\alpha_i\gt0$, and $V_i$ is the covariance matrix of the places in $N(i)$. It is positive semidefinite. For positive definite matrices $\Lambda_i$ on $N(i)$ put

$$M_i=\alpha_iV_i+\Lambda_i,\qquad X_i=M_i^{-1},\qquad S_{-i}z=\sum_{j\neq i}E_jX_jz_j,\qquad Sz=\sum_jE_jX_jz_j.$$

Equation (15) of the article says

$$\Lambda_iw=\left(S_{-i}^{-1}E_iw\right)_i\qquad\text{for all }i\text{ and all }w\text{ on }N(i).\tag{1}$$

For symmetric matrices, $A\le B$ means that $w\cdot Aw\le w\cdot Bw$ for all $w$. We use two facts. If $0\lt A\le B$, then $B^{-1}\le A^{-1}$. And if $D\ge0$ and $w\cdot Dw=0$, then $Dw=0$.

*Theorem 1.* Let all $V_i$ be positive definite. Then (1) has at most one solution with all $\Lambda_i$ and all $S_{-i}$ positive definite.

*Theorem 2.* Let all $V_i$ be positive semidefinite, and let every place belong to $N(i)$ for at least three traders $i$. Then (1) has at most one solution with all $\Lambda_i$ positive definite.

In Theorem 2 the matrices $S_{-i}$ are positive definite by themselves: $z\cdot S_{-i}z=\sum_{j\neq i}z_j\cdot X_jz_j$ is zero only if $z_j=0$ for all $j\neq i$, and these traders still cover every place.

## The idea

Compare two solutions by the largest factor $t$ between them. If $t\gt1$, all steps of (1) can only bring the solutions closer to each other or keep the factor. The factor can stay the same only in directions in which risk plays no role, that is, for orders that cancel out, such as buying an asset in one exchange and selling it in another. A count of such directions, with three traders at every place, shows that there are too few of them to support each other.

## The proof

Let $\Lambda$ and $\Lambda'$ be two solutions. We write a prime on $M'_i$, $X'_i$ and $S'_{-i}$ for the second. Let $t$ be the smallest number with $t\ge1$ and

$$\Lambda_j\le t\Lambda'_j\quad\text{and}\quad\Lambda'_j\le t\Lambda_j\qquad\text{for all }j.$$

It exists, since all these matrices are positive definite and the conditions are closed. If $t=1$, then $\Lambda=\Lambda'$. Suppose $t\gt1$. Then some inequality is sharp: for some $i$ and $w\neq0$ we have $w\cdot\Lambda_iw=tw\cdot\Lambda'_iw$ or the same with the two solutions exchanged. We name the solutions so that the first holds. The names then stay fixed.

### Step 1. What a sharp inequality forces

*Claim.* Let $i$ be any trader and $w$ any vector on $N(i)$ with $w\cdot\Lambda_iw=tw\cdot\Lambda'_iw$. Put $u=S_{-i}^{-1}E_iw$. Then for every $j\neq i$ the vector $q_j=X_ju_j$ satisfies

$$V_jq_j=0\qquad\text{and}\qquad\Lambda_jq_j=t\Lambda'_jq_j.\tag{2}$$

*Proof.* As $t\gt1$ and $V_j\ge0$, we have $M_j\le\alpha_jV_j+t\Lambda'_j\le tM'_j$. So $X_j\ge\frac{1}{t}X'_j$ for all $j$. Therefore $S_{-i}\ge\frac{1}{t}S'_{-i}$ and $S_{-i}^{-1}\le tS'^{-1}_{-i}$. By (1),

$$w\cdot\Lambda_iw=E_iw\cdot S_{-i}^{-1}E_iw\le tE_iw\cdot S'^{-1}_{-i}E_iw=tw\cdot\Lambda'_iw.$$

The two ends are equal. So the positive semidefinite matrix $tS'^{-1}_{-i}-S_{-i}^{-1}$ vanishes on $E_iw$, that is, $u=tS'^{-1}_{-i}E_iw$. Hence $S_{-i}u=E_iw$ and $\frac{1}{t}S'_{-i}u=E_iw$, and

$$0=u\cdot\left(S_{-i}-\frac{1}{t}S'_{-i}\right)u=\sum_{j\neq i}u_j\cdot\left(X_j-\frac{1}{t}X'_j\right)u_j.$$

No term is negative, so each is zero, and $q_j=X_ju_j=\frac{1}{t}X'_ju_j$. This gives $M_jq_j=u_j=tM'_jq_j$, that is,

$$\left(\Lambda_j-t\Lambda'_j\right)q_j=(t-1)\alpha_jV_jq_j.$$

Multiply by $q_j$. The left side is at most $0$ and the right side is at least $0$. So both are $0$. Then $q_j\cdot V_jq_j=0$, so $V_jq_j=0$, and the left side is the zero vector. $\square$

For each trader $j$ let $W_j$ be the space of all $w$ on $N(j)$ with $V_jw=0$ and $\Lambda_jw=t\Lambda'_jw$. By the claim all $q_j$ lie in $W_j$. For the $w\neq0$ from above, $\sum_{j\neq i}E_jq_j=S_{-i}u=E_iw\neq0$. So at least one $W_j$ is not zero.

*Theorem 1 is now proved:* if all $V_j$ are positive definite, all $W_j$ are zero. This is a contradiction, and so $t=1$. Three traders at every place were not needed.

### Step 2. Directions without risk are halved

Let $i$ be any trader and $w\in W_i$. Then $w\cdot\Lambda_iw=tw\cdot\Lambda'_iw$, so Step 1 holds for $i$ and $w$. By (1), $u_i=\Lambda_iw$. As $V_iw=0$, also $M_iw=\Lambda_iw=u_i$, so $X_iu_i=w$. Therefore

$$Su=S_{-i}u+E_iX_iu_i=2E_iw.\tag{3}$$

And $X_ju_j\in W_j$ for all $j$: for $j\neq i$ by (2), for $j=i$ because $X_iu_i=w$.

### Step 3. The count

Let $U$ be the sum of the spaces $E_jW_j$ in the space of vectors on $K$, and let $d$ be its dimension. By Step 1, $d\gt0$. Let $P=S^{-1}U$, which also has dimension $d$. By (3), $P$ is spanned by the vectors $u$ of Step 2, for all $i$ and all $w\in W_i$. Let $r_j$ be the dimension of the space of all $z_j$ with $z\in P$.

*(a) $\dim W_j=r_j$.* By Step 2, $X_j$ maps the vectors $z_j$ with $z\in P$ into $W_j$. The map is one to one, since $X_j$ is invertible. It reaches every $w\in W_j$: take $i=j$ in Step 2.

*(b) $2d=\sum_jr_j$.* Let $B_j$ be the map $z\mapsto E_jX_j\left(S^{-1}z\right)_j$. By (a) it maps $U$ into $E_jW_j$, which is a part of $U$. On $E_jW_j$ it is multiplication by $\frac{1}{2}$: for $w\in W_j$, (3) gives $S^{-1}E_jw=\frac{1}{2}u$, and $X_ju_j=w$. A map of $U$ into a subspace on which it multiplies by $\frac{1}{2}$ has as its trace half the dimension of the subspace. So the trace of $B_j$ on $U$ is $\frac{r_j}{2}$. The sum of all $B_j$ is $SS^{-1}$, the identity, and its trace on $U$ is $d$.

*(c) $\sum_jr_j\ge3d$.* The space $P$ has dimension $d$, so there are $d$ places such that a vector in $P$ is determined by its values there, and all values occur. Then $r_j$ is at least the number of these places that lie in $N(j)$. Each of the $d$ places lies in $N(j)$ for at least three traders $j$. The sum over $j$ gives (c).

By (b) and (c), $2d\ge3d$ with $d\gt0$. This is a contradiction. So $t=1$ and $\Lambda=\Lambda'$. $\blacksquare$

## Remarks

*Where three traders are used.* Only in (c). With two traders at a place the count would give $2d\ge2d$ and no contradiction.

*The first theorem in Lean.* If all $V_j$ are positive definite, there is $\delta\gt0$ with $\alpha_jV_j\ge\delta\Lambda_j$ and $\alpha_jV_j\ge\delta\Lambda'_j$ for all $j$. Then $M_j\le sM'_j$ with $s=1+\frac{t-1}{1+\delta}\lt t$, and the same with the solutions exchanged. Following $s$ through (1) gives $\Lambda_i\le s\Lambda'_i$ and $\Lambda'_i\le s\Lambda_i$, against the choice of $t$. This is the known argument for maps that grow less than in proportion.

*What is left.* If some $\Lambda_i$ is only positive semidefinite, there may be no smallest factor $t$ between two solutions, and the inverse in (1) may not exist. The proof says nothing about such solutions.

*The example.* One asset with variance $1$ in two exchanges gives two places, and all entries of $V_i$ are $1$. Trader $0$ is at both places with $\alpha_0=2$. Two traders are at the first place only and two at the second only, with $\alpha=1$. Let all $\Lambda_i$ be the identity. For $i=0$: the four others have $M_j=2$, so $S_{-0}$ is the identity, and (1) holds. For a trader at the first place only: $M_0$ has the rows $(3,2)$ and $(2,3)$, so $X_0$ has the rows $\left(\frac{3}{5},-\frac{2}{5}\right)$ and $\left(-\frac{2}{5},\frac{3}{5}\right)$. With one other trader at the first place and two at the second, $S_{-i}$ has the rows $\left(\frac{11}{10},-\frac{2}{5}\right)$ and $\left(-\frac{2}{5},\frac{8}{5}\right)$ and the determinant $\frac{8}{5}$. So the first entry of $S_{-i}^{-1}$ is $1$, as (1) asks. The second exchange is the same by symmetry.
