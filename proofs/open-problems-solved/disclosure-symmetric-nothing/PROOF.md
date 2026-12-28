# Full Proof: Symmetric Interval Disclosure in Two-Buyer Myerson Auctions

**Problem:** D. Halpern, G. Kehne, and J. Tucker-Foltz, *"Can Buyers Reveal for a Better Deal?"*, `arXiv:2106.13882v2` (also IJCAI 2022), Conjecture 3.3:
> "For $v_A, v_B \sim U[0,1]$ nondisclosure maximizes expected buyer welfare for the class of all symmetric message sets which are interval partitions."

**Result:** **TRUE**, proved in full for all symmetric interval partitions of $[0, 1]$, finite or infinite via **Leftmost-Merge Monotonicity**, and verified completely in Lean 4 ([Main_full.lean](Main_full.lean), no `sorry`, no `native_decide`, axioms `[propext, Classical.choice, Quot.sound]`).

## Exact Cell-Pair Utility Formula

For two independent buyers $v_A, v_B \sim U[0, 1]$ revealing intervals $[a, b]$ and $[c, d]$, Myerson's auction assigns virtual values $\phi_A(v_A) = 2v_A - b$ and $\phi_B(v_B) = 2v_B - d$. Buyer A wins iff $v_A \ge \max\{a, b/2, v_B + (b - d)/2\}$. Writing $L = \max(a, b/2)$, $\mathrm{shift} = (b - d)/2$, $v_1 = L - \mathrm{shift}$, $v_2 = b - \mathrm{shift}$, the unnormalized expected utility of buyer A on $[a, b] \times [c, d]$ is:
$$u_A(a, b, c, d) = \int_c^d \frac{1}{2}\bigl(\max\{0,\, b - \max(L, v + \mathrm{shift})\}\bigr)^2\,dv.$$
It is homogeneous of degree $3$: for all $s > 0$, $u_A(sa, sb, sc, sd) = s^3 u_A(a, b, c, d)$ (`uA_scale`).

## Leftmost-Merge Monotonicity

Let $P = ([0, m], [m, b], K_1, \dots, K_r)$ be any finite symmetric interval partition of $[0, 1]$ with $r \ge 0$ remaining cells $K_j = [c_j, d_j]$ satisfying $b \le c_j \le d_j$. Merging the leftmost two intervals $[0, m]$ and $[m, b]$ into $[0, b]$ gives $P' = ([0, b], K_1, \dots, K_r)$, and (`welfare_merge_diff`):
$$\frac{1}{2}\bigl(W(P') - W(P)\bigr) = S(0, m, b) + \sum_{j=1}^r C_{\mathrm{right}}(0, m, b;\, c_j, d_j),$$
where:
$$S(0, m, b) = u_A(0, b, 0, b) - u_A(0, m, 0, m) - u_A(0, m, m, b) - u_A(m, b, 0, m) - u_A(m, b, m, b),$$
$$C_{\mathrm{right}}(0, m, b;\, c, d) = \bigl(u_A(0, b, c, d) - u_A(0, m, c, d) - u_A(m, b, c, d)\bigr) + \bigl(u_A(c, d, 0, b) - u_A(c, d, 0, m) - u_A(c, d, m, b)\bigr).$$

*(Note: $C_{\mathrm{left}}$ can be negative when $K$ lies to the left of $[a, b]$, which is why merging the **leftmost** two cells eliminates all $C_{\mathrm{left}}$ terms.)*

### 1. Self-term: $S(0, m, b) \ge 0$ (`selfTerm_nonneg`)

For $b = 0$, $m = 0$ and $S(0, 0, 0) = 0$. For $b > 0$, scaling by $1/b$ gives $S(0, m, b) = b^3 S(0, t, 1)$ with $t = m/b \in [0, 1]$:
- If $t \le 1/2$: $S(0, t, 1) = 0$ (matching the paper's result that $W([0, t, 1]) = 1/6$ for $t \in [0, 1/2]$).
- If $t > 1/2$: $S(0, t, 1) = \frac{1}{2}t(t - 1/2)(1 - t) \ge 0$.

### 2. Right cross-term: $C_{\mathrm{right}}(0, m, b;\, c, d) \ge 0$ (`crossRight_nonneg`)

For $d = 0$, all terms vanish. For $d > 0$, scaling by $1/d$ reduces to $d = 1$ with $0 \le m \le b \le c \le 1$. All 9 nonempty piecewise-polynomial regions collapse to $0$ or explicit nonnegative expressions:

1. **$c = 1$ or $m = b$ or $m = 0$:** all terms cancel to $0$.
2. **$c \ge 1/2$, $b \le 2c - 1$ (regions R2, R6):** $C_{\mathrm{right}} = 0$.
3. **$c \ge 1/2$, $m \le 2c - 1 < b$ (regions R3, R7):** $C_{\mathrm{right}} = 0$.
4. **$c \ge 1/2$, $2c - 1 < m$, and $2m - b \le 2c - 1$ (regions R4, R8):**
   $$C_{\mathrm{right}} = \frac{(1 + m - 2c)^2 (2 - c - m)}{24} \ge 0.$$
5. **$c \ge 1/2$, $2c - 1 < m$, and $2c - 1 < 2m - b$ (region R9):**
   Setting $u = 1 - c \ge 0$, $s = (2m - b) - (2c - 1) \ge 0$, $r = b - m \ge 0$ (so $s + 2r \le u$, hence $u - s \ge 2r$):
   $$C_{\mathrm{right}} = \frac{r\bigl(6su + 3r(u - s) - r^2\bigr)}{24} \ge \frac{r(6su + 5r^2)}{24} \ge 0.$$
6. **$c < 1/2$, $m \le b/2$ (region R1):**
   $$C_{\mathrm{right}} = \frac{m^2(3c - m)}{24} \ge 0.$$
7. **$c < 1/2$, $m > b/2$ (region R5):**
   $$C_{\mathrm{right}} = \frac{(b - m)\,Q_5(m, b, c)}{24}, \qquad Q_5(m, b, c) = 6(2m - b) + 3c(3b - 5m) + (b - m)(2b - 5m).$$
   $Q_5$ is affine in $c \in [b, 1/2]$, so it is a convex combination of $Q_5(m, b, b)$ and $Q_5(m, b, 1/2)$. Writing $t = m/b \in [1/2, 1]$:
   $$Q_5(tb, b, b) = b\left((1 - 2b)\cdot 6(2t - 1) + 2b\cdot\frac{5t^2 + 2t - 1}{2}\right) \ge 0,$$
   $$Q_5(tb, b, 1/2) = b\left((1 - 2b)\cdot \frac{3}{2}(3t - 1) + 2b\cdot\frac{5t^2 + 2t - 1}{2}\right) \ge 0,$$
   since $1 - 2b \ge 0$, $2t - 1 \ge 0$, $3t - 1 \ge 1/2 > 0$, and $5t^2 + 2t - 1 \ge 5/4 > 0$.

### 3. Induction (`sym_interval_disclosure_le_one_sixth`)

By structural induction on the list of cells, repeatedly merging the leftmost two intervals increases welfare monotonically and terminates at the nondisclosure partition $\{[0, 1]\}$, whose welfare is $2 u_A(0, 1, 0, 1) = 1/6$. Therefore,
$$W(P) \le \frac{1}{6}$$
for **every** finite symmetric interval partition $P$ of $[0, 1]$. $\square$

### 4. Infinite Interval Partitions

Lean covers every partition of $[0, 1]$ into intervals (`IntervalPartition.welfare_le_one_sixth`). It takes as cut points the endpoints of the cells hit by the dyadic points of level $n$, applies the finite theorem and passes to the limit by dominated convergence. A second argument, on paper only, runs as follows.

Let $P$ be any partition of $[0, 1]$ into intervals (single-point cells allowed). Fix $\varepsilon > 0$ and $h > 0$. Since each positive-length cell contains a distinct rational, at most countably many cells of $P$ have positive length. Keep finitely many of them so that the unkept positive-length cells have total length at most $\varepsilon$. The complement in $[0, 1]$ is a finite union of gaps; subdivide each gap into finitely many cells of length at most $h$. This yields a finite symmetric interval partition $P'$.

1. Each buyer's payoff lies in $[0, 1]$ (so the sum of both payoffs lies in $[0, 2]$). Pairs $(v_A, v_B)$ where at least one value lies in an unkept positive-length cell have probability at most $2\varepsilon$, contributing at most $4\varepsilon$ to $W(P) - W(P')$.
2. For all remaining pairs $(v_A, v_B)$, each value lies in a kept cell or is a single-point cell of $P$:
   - A buyer whose value is a single point receives $0$ in $P$ and $\ge 0$ (at most $h$) in $P'$.
   - A buyer in a kept cell facing a rival in a kept cell receives the exact same payoff in $P$ and $P'$.
   - A buyer in a kept cell $[a, b]$ facing a rival whose value is a single point $y$ faces rival virtual value $2y - y = y$ in $P$, so pays $\max(a, b/2, (b + y)/2)$. In $P'$, the rival lies in a cell $[c', d']$ containing $y$ with $d' - c' \le h$, so the rival's virtual value is $2y - d' \in [y - h, y]$; thus the buyer's price does not increase (it falls by at most $h/2$), and their payoff in $P'$ is at least their payoff in $P$ (moving by at most $h/2$).

Hence $W(P) \le W(P') + 4\varepsilon + 2h \le \frac{1}{6} + 4\varepsilon + 2h$ (in fact $W(P) \le W(P') + 4\varepsilon \le \frac{1}{6} + 4\varepsilon$). Letting $\varepsilon, h \to 0^+$ yields $W(P) \le \frac{1}{6}$. $\square$

*(Scope note: nondisclosure achieves $1/6$ and no symmetric interval partition achieves more, though nondisclosure is not the unique maximizer: every single common threshold $t \in [0, 1/2]$ also achieves $1/6$, as already shown in the paper. Asymmetric disclosure, Conjecture 3.2 in version 2, is a separate problem.)*
