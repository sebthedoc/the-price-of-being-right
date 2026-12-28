# The free one-sided limit order book: limit theorems and proofs

Source of the question: P. Lakner, J. Reed and F. Simatos, arXiv:1312.2340v3, Sections 2 and 6 (published in Stochastic Systems 7(2), 2017; the journal version was not read). Page numbers are of the arXiv version. Paper proofs, not checked in Lean; checked by a second AI agent, not refereed. We claim no priority; no earlier answer found (arXiv, Zenodo, hexagonmath, HAL, 28 December 2026). The theorems use the paper's Theorem 2.1 and Lemma 5.2 and the coupling of Simatos; they do not use the Lean file of this folder. In Theorem B, the existence of a law for the second rule (price stays at the last removed order) rests on floating-point values; only uniqueness is proved for it. The values 0.2695 and 0.3571 are computed.

## 2. Model and rules

Hypotheses of Theorem 2.1 (p. 11): E J > 0, J in {-j*, ..., 0, 1}, orders arrive at rate lambda and are removed at rate lambda; p = P(J = 1). The book X_t is a finite point measure on Z, empty at time 0. At rate lambda an order is added at price + J; at rate lambda an order at the price is removed, if any. While the book is non-empty the price is its highest atom. A busy period runs from an arrival into an empty book to the next time the book is empty. After the k-th busy period, and until the next arrival, the price is a number S_k in Z, with S_0 = 0. The paper prints no rule for S_k.

A rule is any choice of S_k that uses the first k busy periods and randomness independent of the later arrivals and removals. Condition (R): for a constant c, sup_{k<=n} |S_k + c k| / n -> 0 in probability. Independent identically distributed steps S_k - S_{k-1} with mean -c satisfy (R).

## 3. Theorems

Let alpha = sqrt(2 lambda), B a standard Brownian motion, m_t = min_{s<=t} B_s.

Theorem A. Under (R), (price_{n^2 t}/n, theta_n X_{n^2 t}) converges weakly to (W_t, (1/E J) 1_[L_t, W_t] (y) dy), where L = alpha c m and W = alpha (E J (B - m) + c m). Skorokhod topology, vague topology for the book.

Corollary. (i) If c = E J then W = alpha E J B, L = inf W: the conjecture holds in full. (ii) If c differs from E J, W is not a Brownian motion with any drift and variance: the conjecture's price statement is false. (iii) If c >= 0 then L = inf W and the book statement holds with this W; W is a Brownian motion perturbed at its minimum for c > 0 (W = alpha E J B + (1 - E J/c) inf W) and a reflected one for c = 0. (iv) If c < 0 then L = alpha c m increases, inf_[0,t] W = 0, and the limiting book sits on [L_t, W_t], not on [inf W, W].

Theorem B (three rules). Let a tree be a Galton-Watson tree with offspring law P(k) = 2^(-k-1), every node, root included, carrying an independent copy of J; S_v is the sum of the copies from the root to v, and M = min_v S_v. Let r_1 be the probability that a node has a descendant (itself included) at least one level below it, kappa = E max(0, -M), kappa' = E(-M). Condition (R) holds with
- price of the empty book = past infimum of the price: c = kappa >= 0;
- price stays at the last removed order: c = kappa' = kappa - p (1 - r_1), of either sign;
- price returns to a fixed level: c = 0.

So under the third rule the conjecture is false for every law in the class. Under the first two it is true exactly for the laws with kappa = E J, respectively kappa' = E J. For J in {-1, 1}, P(J = -1) = q in (0, 1/2), there is at most one such q for each rule; for the first rule there is one (computed: 0.2695), and for the second one is found numerically (0.3571), which is not a proof of existence. For J in {0, 1}: kappa = 0, kappa' = -E J, and both rules fail. A rule making the conjecture true for every law with E J <= 1 exists (after each busy period move down by 1 with probability E J, independently), so no statement holds "for every rule".

## 4. Proof of theorem A

4.1 Collapse. For t in the k-th busy period let mu_t = min(S_{k-1}, min of the price in this busy period up to t), and let Y_t be the image of X_t under y -> (y - mu_t)^+. Between busy periods Y_t is empty. Y is the reflected model of the paper (Section 2.1):
- arrival into an empty book at S + J: mu = S + min(0, J), and the atom of Y is at J^+ = (0 + J)^+;
- arrival at y = price + J into a non-empty book: if y >= mu, mu stays and the new atom of Y is at y - mu = pi(Y) + J >= 0; if y < mu, then y < price, so the price and mu stay, and the new atom is mapped to 0 = (pi(Y) + J)^+;
- removal: if the book empties, Y empties. If the next price p' is >= mu nothing else changes. If p' < mu, all remaining atoms are at or below p', mu moves to p', and they are at 0 before and after.
Atoms of X may lie below mu; they are all mapped to 0. The rates do not depend on S, and S uses nothing from the future, so Y is the Markov process of Section 2.1 started empty, whatever the rule.

4.2 Price. In the k-th busy period price = mu + pi(Y) = S_{k-1} + d_t + pi(Y_t) with d_t = mu_t - S_{k-1} <= 0; between busy periods price = S_k and pi(Y) = 0. With tau_t the number of busy periods begun by t and D_k = -d at the end of period k,

  | price_t - pi(Y_t) - S_{tau_t} | <= D_{tau_t} + |S_{tau_t} - S_{tau_t - 1}|.        (1)

4.3 Trees (coupling of Simatos, arXiv:1210.7062, without its barrier). Designate one order at the price (highest, among equals the latest born). Orders arriving while u is designated are children of u, at position pos(u) + J. By memorylessness each order is designated for a total Exp(lambda) time, so its number of children has law 2^(-k-1). A busy period is one such tree (critical, finite a.s.), rooted at S_{k-1} + J; the trees are independent copies. Every node is designated before the book empties, and the price is then its position. Hence D_k = max(0, -M_k).

4.4 Tail. Mean offspring 1, so the expected number of nodes of generation n whose path has a property equals the probability that the walk J_1 + ... + J_n has it. Counting first passages, P(D >= x) <= P(walk ever <= -x). If P(J < 0) > 0, take theta > 0 with E e^(-theta J) = 1 and apply Ville's inequality: P(D >= x) <= e^(-theta x). Otherwise D = 0. So max_{k<=Cn} D_k = O(log n) in probability.

4.5 Counting busy periods. Let Z = arrivals minus removal rings, M_t = number of orders. Then M = Z - min Z, and A = -min Z counts the rings at an empty book. Between consecutive busy periods the number of such rings is geometric with mean 1, independently. By the law of large numbers and A_{n^2 t} = O(n), sup_{t<=T} |tau_{n^2 t} - A_{n^2 t}|/n -> 0 in probability.

4.6 Limit. tau_{n^2 T} <= Cn with high probability. By (R), |S_k - S_{k-1}| = o(n) uniformly for k <= Cn, and S_{tau}/n = -c A/n + o(1). With (1) and 4.4: price^n_t = pi(Y^n)_t - c A^n_t + o(1) uniformly on [0, T]. The paper's Theorem 2.1 with Lemma 5.2 gives joint convergence of Y^n, its mass M^n and its price, and in the limit mass = price / E J; so sup |pi(Y^n) - E J M^n| -> 0 in probability. By Donsker Z^n -> alpha B, and M^n, A^n are continuous functions of Z^n. Hence price^n -> alpha (E J (B - m) - c (-m)) = W.

4.7 Book. X_t consists of the atoms of Y_t above 0, shifted by mu_t, and of Y_t({0}) orders in [mu_t - j*, mu_t]; mu_t/n = S_{tau}/n + o(1) -> L_t. The limit of Y^n is continuous in t with density at most 1/E J, so sup_{t<=T} Y^n_t([0, eps]) <= eps/E J + o(1) and Y^n_t({0}) -> 0. So for f continuous with compact support the integral of f against theta_n X_{n^2 t} tends to (1/E J) times the integral of f over [L_t, W_t], uniformly in t and jointly with the price. QED

4.8 Corollary. (i), (iv) are read off; for (iv), W >= alpha c m >= 0 and W_0 = 0. For c >= 0, W >= alpha c m_t at all s <= t, with equality at the last time B is at its minimum m_t, so inf_[0,t] W = L_t. (ii) W - alpha E J B = alpha (c - E J) m. If c <= 0, W >= 0, while a Brownian motion with drift and the same quadratic variation alpha^2 (E J)^2 t takes negative values. If c > 0, m = inf W/(alpha c), so B and W generate the same filtration; if W were Brownian with drift nu and variance s^2, uniqueness of the semimartingale decomposition would give alpha (c - E J) m_t = nu t. The left side is not constant and is flat outside a null set, so c = E J. QED

Remark. The same proof shows: if S_{floor(ns)}/n -> f(s) uniformly in probability for a continuous function f, then W = alpha E J (B - m) + f(-alpha m).

## 5. Proof of theorem B

Lemma. The last order removed in a busy period is at the lowest position that occurs in it. Proof. Let l be that position and look at the last removal of an order at l. An order is removed only when it is at the price, so no order is higher; none is lower; and no other order at l is left, since this is the last such removal. So the book is empty. QED

First rule: by induction S_{k-1} is the past infimum when period k starts, and S_k = S_{k-1} - D_k. The D_k are independent copies of D, so c = E D = kappa. Second rule: by the lemma S_k = S_{k-1} + M_k. The M_k are independent copies of M, M <= J_root <= 1, and the lower tail is that of 4.4; so c = E(-M). Since M <= 1 and M is an integer, E max(0, M) = P(M = 1) = P(J_root = 1 and no descendant of the root is below the root) = p (1 - r_1). Third rule: S_k is constant.

The family J in {-1, 1}. Coupling the steps by one uniform variable each, M decreases in q, so kappa and kappa' increase in q; both are continuous on compact subsets of (0, 1/2) (finite-depth probabilities are polynomials in q and the tail of 4.4 is uniform there); E J = 1 - 2q decreases. So each equation has at most one root. As q -> 0, kappa -> 0 and kappa' -> -1. For the first rule kappa >= q, which exceeds E J for q > 1/3, so a root exists. For the second, kappa' - E J = -0.37 at q = 0.3 and 0.30 at q = 0.4 (recursion below, computed in floating point), so a root exists.

Recursion. r_y = probability that a node has a descendant at least y levels below it: r_y = 1 for y <= 0, r_y = w_y/(1 + w_y), w_y = E r_{y+J}; kappa = sum_{y>=1} w_y, and kappa' = sum_{y>=1} r_y - E J.
