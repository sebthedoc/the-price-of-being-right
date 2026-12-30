> Priority note (30 December 2026). Answered earlier by others. The open-math-agents registry (lefttosolve2), in a proof by an AI agent in Lean dated 28 November 2026 ([proofs/arxiv-1801.06737.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1801.06737.lean), credited there to ricnov), claims both conjectures of the paper; we have not compiled it or checked it. Our answer came later, on 26 December 2026, and our search had missed it. What this page adds is our own proof, checked in Lean, which does not need the two assumptions of the paper on gains, losses and the mean. Not counted as solved here.

# Proof on paper

**Theorem.** Let R(1), R(2), ... be i.i.d. vectors of gross returns of finitely many assets, 0 <= R_j <= M, one asset having R >= c > 0 (cash has R = 1). Let P_j be the product of n of them, W_w = sum w_j P_j the wealth after n periods of a holder who buys the weights w (w_j >= 0, sum 1) and does not trade, G_n = sup_w E log W_w. Then G_{n+1}/(n+1) <= G_n/n for n >= 1. Conjecture 1 is the case of cash and one bet, w = (1-K, K).

1. *The best weights and their prices.* Fix 0 < d < 1 and take the best weights k among those with at least d in the safe asset. For any other such w, wealth is concave in the weights, so E[W_w/W_k] <= 1. Any weights mixed with d of the safe asset are allowed, so **E[P_j/W_k] <= 1/(1-d) for every asset j**.
2. *One period more.* Let x = (x_1, ..., x_{n+1}) be the returns of n+1 periods and x_{-i} the same without period i. Put Z(x) = prod_i W_k(x_{-i})^(-1/n). Each period is left out once, so P_j(x) = prod_i P_j(x_{-i})^(1/n), and
   P_j(x) Z(x) = prod_i [ (P_j/W_k)(x_{-i}) ]^(1/n).
3. *Loomis and Whitney (1949), for product measures:* E prod_i f_i(x_{-i})^(1/n) <= prod_i (E f_i)^(1/n). So E[P_j Z] <= A := (1-d)^(-(n+1)/n) for every j, and E[W_w Z] <= A for every w.
4. log y <= y - 1 with y = W_w Z/A gives E log W_w <= log A - E log Z = log A + ((n+1)/n) E log W_k <= log A + ((n+1)/n) G_n.
5. Divide by n+1 and let d go to 0. []

Tools that are known: the first-order condition of log-optimal portfolios (Cover; Algoet and Cover 1988), the inequality of Loomis and Whitney (1949).
