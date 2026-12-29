# Polynomial Clique Aggregation for (K_a + K_b)-Free Graphs (Problem 287, part)

Date: 29 December 2026
Reference paper: Romain Bourneuf, Alex Crane, Dylan McKellips, Blair D. Sullivan, and Stephan Thomasse, "Clique Aggregation in Hereditary Graph Classes", `arXiv:2612.27179v1` (`math.CO`), submitted 16 December 2026, Conjecture 1.

## 1. Status and Exact Definitions from arXiv:2612.27179v1

### Version and external status
As of 29 December 2026, only version v1 of `arXiv:2612.27179` exists on arXiv (submitted 16 December 2026). No subsequent version, erratum, or companion GitHub/Zenodo release was found in web or arXiv checks.

### Verbatim definitions
- Epsilon-density: "for any $\varepsilon>0$, we say an $n$-vertex graph is $\varepsilon$-dense if it has at least $(1-\varepsilon)\binom{n}{2}$ edges."
- Definition 1 (Clique Aggregator, Alon et al. 2025): "Let $G$ be a graph and $\varepsilon>0$. An $\varepsilon$-aggregator $\mathcal{A}$ for $G$ is a collection of induced subgraphs of $G$ with both of the following properties:
  - Every member of $\mathcal{A}$ is $\varepsilon$-dense.
  - For every clique $K$ in $G$, there is a member $G[X]\in\mathcal{A}$ such that $K\subseteq X$.
  The size of an $\varepsilon$-aggregator is its number of members."
- Hereditary and strict graph classes: "a graph class is hereditary if it is closed under taking induced subgraphs, and strict if it is not the class of all graphs. For hereditary classes, being strict is equivalent to excluding some fixed graph as an induced subgraph."
- Polynomially aggregating: "We call a graph class polynomially aggregating if, for every fixed $\varepsilon>0$, its $n$-vertex graphs admit $\varepsilon$-aggregators of size polynomial in $n$, with the polynomial allowed to depend on the class and on $\varepsilon$."
- Uniformly strong aggregator: "We call an aggregator $\mathcal{A}$ uniformly strong if for every member $G[X]\in\mathcal{A}$, the following condition holds: for every $v\in X$, $|N[v]\cap X|\geq (1-\varepsilon)|X|$."

### Open conjecture and known bounds
Conjecture 1 (Bourneuf et al.): "Every strict hereditary graph class is polynomially aggregating."

Known general upper bound for strict hereditary classes (Theorem 6 in the paper, Section 9.1):
"Let $\mathcal{C}$ be a strict hereditary class of graphs and let $\varepsilon\in(0,1)$. Every $n$-vertex graph in $\mathcal{C}$ admits an $\varepsilon$-aggregator of size $n^{O_{\mathcal{C},\varepsilon}(\log\log n)}$. Moreover, such an aggregator can be constructed in $n^{O_{\mathcal{C},\varepsilon}(\log\log n)}$ time."

Classes already proved polynomially aggregating in `arXiv:2612.27179v1`:
1. Hereditary classes of bounded VC-dimension (in fact, polynomially uniformly strongly aggregating).
2. Hereditary classes with the dense Erdos-Hajnal (DEH) property. This includes classes with the strong Erdos-Hajnal property (bounded merge-width, bounded degree, bounded expansion, bounded clique-width, bounded twin-width, H-vertex-minor-free, H-pivot-minor-free, classes excluding a forest and complement of a forest), co-comparability graphs, F-free graphs for every forest F, and H-induced-minor-free graphs (including string graphs).
3. Comparability graphs.

Note on uniformly strong aggregation: the paper proves (Section 3.2 and Section 9.2) that for hereditary classes, polynomial snaring, polynomial strong aggregation, and polynomial uniformly strong aggregation are all equivalent, and that co-bipartite graphs are not polynomially snaring.

## 2. New Results: Polynomial Aggregation for (K_a + K_b)-Free Graphs

We prove that for all integers $a, b \ge 1$, the hereditary class of $(K_a + K_b)$-free graphs (graphs with no induced disjoint union of a clique of size $a$ and a clique of size $b$, equivalently $\overline{K_{a,b}}$-free graphs) is polynomially aggregating, with an explicit self-contained construction running in polynomial time for fixed $a, b, \varepsilon$. In the special case $a = 1$, we further prove that $(K_1 + K_b)$-free graphs are polynomially uniformly strongly aggregating (and hence polynomially snaring).

### Why this class is not covered by arXiv:2612.27179v1
Whenever $\max(a, b) \ge 3$, the class of $(K_a + K_b)$-free graphs contains all triangle-free ($K_3$-free) graphs. Consequently:
1. It does not have bounded VC-dimension (it contains all bipartite graphs).
2. It does not have the DEH property (it contains triangle-free graphs with independence number $o(n)$ and edge density $o(1)$, such as those produced by the triangle-free process of Bohman 2009, which have no linear-size anticomplete pair and no linear-size $\varepsilon$-dense pair for $\varepsilon < 1$). Consequently it also fails SEH and the balanced-separator condition (`lem:deh-balanced-separators`).
3. It is not contained in comparability graphs (it contains $C_5$) or co-comparability graphs (since co-comparability graphs have the DEH property).

In particular, $(K_1 + K_3)$-free graphs (co-claw-free graphs, the complements of claw-free graphs) form a classic hereditary class outside all three frameworks of the paper, and are shown here to be polynomially uniformly strongly aggregating.

### Lemma (Kovari-Sos-Turan bound between disjoint cliques)
Let $1 \le a \le b$ be integers, let $G$ be a $(K_a + K_b)$-free graph, and let $K, L \subseteq V(G)$ be two disjoint cliques of size $M$. Then the number of non-edges of $G$ between $K$ and $L$ is at most
$$e(\overline{G}[K, L]) \le (b - 1)^{1/a} M^{2 - 1/a} + (a - 1) M.$$

Proof: Let $F$ be the bipartite graph on parts $(K, L)$ whose edges are the non-edges of $G$ between $K$ and $L$. Since $K$ and $L$ are cliques in $G$, any copy of $K_{a,b}$ in $F$ with $a$ vertices in $K$ and $b$ vertices in $L$ induces $K_a + K_b$ in $G$, a contradiction. Double-counting $K_{a,1}$ stars in $F$ with $a$ leaves in $K$ and center in $L$, and letting $d_F(y) = |N_F(y) \cap K|$ for $y \in L$ and $\bar{d} = e(F)/M$, we obtain
$$\sum_{y \in L} \binom{d_F(y)}{a} \le (b - 1)\binom{M}{a}.$$
If $\bar{d} < a - 1$, the desired bound holds immediately. Otherwise, by convexity of $x \mapsto \binom{x}{a}$ on $[a-1, \infty)$ (defined as $0$ for $x < a - 1$) and Jensen's inequality,
$$M \frac{(\bar{d} - a + 1)^a}{a!} \le M \binom{\bar{d}}{a} \le (b - 1) \frac{M^a}{a!}.$$
Simplifying yields $\bar{d} \le (b - 1)^{1/a} M^{1 - 1/a} + (a - 1)$, and multiplying by $M$ completes the proof.

Editorial note from independent audit (`swarm6/gate/bourneuf-clique/GATE.md`): the original report `.rct-incoming/hunter-m5-bourneuf-clique/REPORT.md` (kept unaltered) had a minor non-fatal prose typo in the parenthetical above, writing `x < a` instead of `x < a - 1`. For continuity and convexity on $\mathbb{R}$ (avoiding a jump discontinuity at $x = a$), the continuous extension is defined as $0$ for $x < a - 1$ (it still equals $0$ at every integer $k < a$). All inequalities are unaffected.

### Theorem 1 (Polynomial aggregation for (K_a + K_b)-free graphs)
For all integers $1 \le a \le b$ and every $\varepsilon \in (0, 1)$, every $n$-vertex $(K_a + K_b)$-free graph $G$ admits an $\varepsilon$-aggregator of size $n^{O_{a,b}(\varepsilon^{-(a+1)})}$, constructible in $n^{O_{a,b}(\varepsilon^{-(a+1)})}$ time.

Proof: Set $\eta = \varepsilon / 8$ and choose
$$M = \max\left(\left\lceil \frac{4}{\eta} \right\rceil, \left\lceil \left(\frac{8 b^{1/a}}{\eta}\right)^a \right\rceil, \left\lceil \frac{8a}{\eta} \right\rceil\right) = O_{a,b}(\varepsilon^{-a}).$$
Then $M \ge 32/\varepsilon \ge 32$, and
$$(b - 1)^{1/a} M^{-1/a} + (a - 1) M^{-1} < b^{1/a} M^{-1/a} + a M^{-1} \le \frac{\eta}{8} + \frac{\eta}{8} = \frac{\eta}{4}.$$

Construct greedily an inclusion-maximal family $K_1, \dots, K_s$ of pairwise disjoint cliques of size $M$ in $G$, and set $D = K_1 \cup \dots \cup K_s$, so $|D| = sM$. By maximality, the induced subgraph $G[V(G) \setminus D]$ contains no clique of size $M$, so every clique $K$ of $G$ satisfies $|K \setminus D| \le M - 1$.

Case 1: $s \le 8 / \varepsilon$.
Then $|D| \le 8M / \varepsilon$, so every clique $K$ of $G$ has size at most $|D| + M - 1 \le (8/\varepsilon + 1) M$. Let $\mathcal{A}$ consist of all cliques of $G$. Every member is $0$-dense (hence $\varepsilon$-dense), every clique is covered, and $|\mathcal{A}| \le \sum_{i=0}^{(8/\varepsilon+1)M} \binom{n}{i} = n^{O_{a,b}(\varepsilon^{-(a+1)})}$.

Case 2: $s > 8 / \varepsilon$.
Note that $s \ge 9$ and $|D| = sM > 8M/\varepsilon \ge 256$. Define
$$\mathcal{A} = \{ G[D \cup S] : S \subseteq V(G) \setminus D,\ S \text{ is a clique},\ |S| \le M - 1 \}.$$
- Coverage: For every clique $K$ of $G$, the set $S = K \setminus D$ is a clique in $V(G) \setminus D$ of size at most $M - 1$, so $K \subseteq D \cup S$ and $G[D \cup S] \in \mathcal{A}$.
- Density: Within each $K_i$ there are $0$ non-edges. Between distinct $K_i$ and $K_j$, by the lemma above and our choice of $M$, there are at most $(\eta/4) M^2$ non-edges. Hence the number of non-edges inside $D$ is at most
  $$\binom{s}{2} \cdot \frac{\eta}{4} M^2 < \frac{\eta}{8} s^2 M^2 = \frac{\varepsilon}{64} |D|^2.$$
  Within $S$ there are $0$ non-edges because $S$ is a clique. Between $S$ and $D$, since $|S| \le M - 1 < (\varepsilon/8)|D|$, there are at most $|S|\cdot |D| < (\varepsilon/8)|D|^2$ non-edges. Thus the total number of non-edges in $G[D \cup S]$ is at most
  $$\left(\frac{\varepsilon}{64} + \frac{\varepsilon}{8}\right) |D|^2 < \frac{\varepsilon}{4} |D|^2 < \varepsilon \binom{|D|}{2} \le \varepsilon \binom{|D \cup S|}{2},$$
  since $|D| > 8$ implies $\binom{|D|}{2} = |D|(|D|-1)/2 > |D|^2/4$. So every member of $\mathcal{A}$ is $\varepsilon$-dense.
- Size and running time: For $n \ge 2$, $|\mathcal{A}| \le \sum_{i=0}^{M-1} \binom{n}{i} \le n^M = n^{O_{a,b}(\varepsilon^{-a})}$. Finding $K_1, \dots, K_s$ greedily and enumerating all cliques $S \subseteq V(G) \setminus D$ of size at most $M - 1$ takes $n^{O_{a,b}(\varepsilon^{-a})}$ time.

In both cases, $\mathcal{A}$ is an $\varepsilon$-aggregator of size and construction time $n^{O_{a,b}(\varepsilon^{-(a+1)})}$.

### Theorem 2 (Uniformly strong aggregation for (K_1 + K_b)-free graphs)
For every integer $b \ge 1$ and every $\varepsilon \in (0, 1)$, every $n$-vertex $(K_1 + K_b)$-free graph $G$ admits a uniformly strong $\varepsilon$-aggregator of size $n^{O(b/\varepsilon^2)}$, constructible in $n^{O(b/\varepsilon^2)}$ time.

Proof: Set $M = \max(b, \lceil 4b/\varepsilon \rceil)$ and construct greedily an inclusion-maximal collection $K_1, \dots, K_s$ of pairwise disjoint cliques of size $M$ in $G$, with $D = K_1 \cup \dots \cup K_s$.

If $s \le 4/\varepsilon$, then every clique $K$ of $G$ has size at most $(4/\varepsilon + 1) M$, so outputting all cliques of $G$ gives a uniformly strong $\varepsilon$-aggregator of size $n^{O(b/\varepsilon^2)}$.

If $s > 4/\varepsilon$, define $\mathcal{A} = \{ G[D \cup S] : S \subseteq V(G) \setminus D,\ S \text{ is a clique},\ |S| \le M - 1 \}$. Coverage and the size bound $|\mathcal{A}| \le n^M = n^{O(b/\varepsilon)}$ follow as in Theorem 1. For the minimum closed-degree condition, note that because $G$ is $(K_1 + K_b)$-free and each $K_j$ is a clique of size $M \ge b$, every vertex $v \in V(G)$ has at most $b - 1$ non-neighbors in each $K_j$. Hence every $v \in V(G)$ has at most
$$s(b - 1) = \frac{b - 1}{M} |D| < \frac{b}{M} |D| \le \frac{\varepsilon}{4} |D|$$
non-neighbors in $D$.
- If $v \in S$, then $v$ has $0$ non-neighbors in $S$ and at most $(\varepsilon/4)|D|$ non-neighbors in $D$, so $|(D \cup S) \setminus N[v]| \le (\varepsilon/4)|D| < \varepsilon |D \cup S|$.
- If $v \in D$, then $v$ has at most $(\varepsilon/4)|D|$ non-neighbors in $D$ and at most $|S| \le M - 1 < (\varepsilon/4) sM = (\varepsilon/4)|D|$ non-neighbors in $S$, so $|(D \cup S) \setminus N[v]| \le (\varepsilon/2)|D| < \varepsilon |D \cup S|$.

Finally, since $|D \cup S| \ge |D| > 16$, the average-degree bound yields
$$\sum_{v \in D \cup S} |(D \cup S) \setminus N[v]| \le \frac{\varepsilon}{2} |D \cup S|^2 \le \varepsilon |D \cup S|(|D \cup S| - 1),$$
so every member $G[D \cup S]$ is also $\varepsilon$-dense.

## 3. Verification

Independently audited in `swarm6/gate/bourneuf-clique/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11334`. Source definitions, Conjecture 1, and novelty exclusions were checked directly against `arXiv:2612.27179v1` (`arxiv.tex`). All key inequalities in the Lemma, Theorem 1, and Theorem 2 were independently checked numerically in Python for $a \in \{1, 2, 3, 4\}$, $b \in \{a, a+1, a+3\}$, and $\varepsilon \in \{0.99, 0.5, 0.2, 0.1, 0.01\}$.

## 4. What Remains Open

- Conjecture 1 of `arXiv:2612.27179v1` itself remains open.
- A natural next target beyond $(K_a + K_b)$-free graphs is the class of $r K_t$-free graphs for $r \ge 3$.
- No Lean 4 formalisation yet.
