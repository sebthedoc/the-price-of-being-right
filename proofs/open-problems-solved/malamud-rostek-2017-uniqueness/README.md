# With many connected exchanges, price impacts are settled in only one way

When assets trade in many connected exchanges, is there only one equilibrium?

*Who asked.* Semyon Malamud and Marzena Rostek, Decentralized Exchange, American Economic Review 107(11), 2017, 3320 to 3362 ([10.1257/aer.20140759](https://doi.org/10.1257/aer.20140759)). In footnote 18 on page 3335 they write:

"While Theorem 1 only establishes the existence of an equilibrium, we conjecture that equilibrium is globally unique. This is true in all of the examples in the paper and is confirmed by extensive numerical simulations."

Risky assets are traded in several exchanges at the same time. Each trader can use some of the exchanges and not the others, and so the exchanges are connected through the traders. Everybody dislikes risk and is large enough to move prices. The *price impact* of a trader says by how much each price rises if the trader buys one unit more. It depends on how the others react to prices. But how they react depends on their own price impacts. An equilibrium is a set of price impacts that fits together: each trader expects exactly the price impact that the orders of the others produce.

*The answer.* The conjecture holds. In every market of the article, price impacts that are zero for some combinations of orders included, equation (15), with inverses read as the Moore-Penrose inverses of the article's footnote 13, has at most one solution. So there is never more than one equilibrium in demand schedules that are functions of the prices, the schedules of the article's definition.

A solution need not exist. Part (iii) of the article's Theorem 1 says: "Equilibrium exists and is locally unique, generically in risk aversions and the covariance matrix." Take one asset traded in four exchanges, with one dealer for each pair of exchanges, so that every exchange has three traders. Then equation (15) has no solution, whatever the six risk aversions and the variance. The failure is therefore not confined to special values that "generically" could set aside. The article's appendix obtains the case in which a trader can trade the same asset twice as a limit of nearby markets; in this market the limit does not solve equation (15). The statement concerns equilibria as the article defines them, with demand strictly downward-sloping in each exchange. Lean checks the example with all risk aversions and the variance equal to 1; the general values are a written proof.

If demands that are perfectly flat for some combination of orders were admitted, which the article's definition (demand strictly downward-sloping in each exchange, given as a function of the prices) excludes, some markets would have a second solution.

*What it means for prices and markets.* The article compares ways to organize trade: one large exchange, several small ones, or several that are linked by a few traders. It asks how price impact and welfare change from one to the other. Such a comparison speaks about one market against another, and it is clear only if each market has one outcome. If there were two, a market could be liquid or illiquid with the same traders and the same assets, depending on what everybody expects. The theorem excludes this. In the markets it covers, expectations alone cannot make an exchange illiquid in this model: the price impacts follow from who can trade where, how the assets move together and how much the traders dislike risk.

*An example with invented figures.* One asset is traded in two exchanges. Two traders use only the first exchange, two others use only the second, and a fifth trader uses both. The variance of the value is $1$. The aversion to risk is $1$ for the four and $2$ for the fifth. Then there is an equilibrium in which one unit more moves the price by exactly one euro, for every trader in every exchange that the trader uses. The fifth trader can trade the same asset twice, so this is the second case above, and there is no other equilibrium. One can also see it by computing. Suppose that everybody first expects a price impact of only one cent and trades accordingly. Then the true price impacts are between $29$ and $51$ cents. If everybody corrects the expectation again and again, all price impacts are within half a cent of one euro after $10$ rounds. If everybody first expects $100$ euros, they get there too, after $16$ rounds. This way of getting there is computed for the example and is not part of the theorem.

*The exact theorems.* Number the assets in all exchanges, so that the same asset in two exchanges counts twice, and let $N(i)$ be those that trader $i$ can trade. Let $V_{N(i)}$ be the covariance matrix of the assets in $N(i)$, let $\alpha_i\gt0$ be the aversion to risk, and let $\Lambda_i$ be the matrix of price impacts. By Theorem 1 of the article the price impacts of an equilibrium are the solutions of

$$
\Lambda_i=\left(\left(\sum_{j\neq i}\left(\alpha_j\bar{V}_{N(j)}+\bar{\Lambda}_j\right)^{-1}\right)^{-1}\right)_{N(i)}\qquad\text{for every trader }i,
$$

where the bar means that the inverse is taken on $N(j)$ and filled up with zeros, and the last index means that only the rows and columns of $N(i)$ are kept. The price impacts determine the demand of each trader.

- *First theorem.* If every $V_{N(i)}$ is positive definite, there is at most one solution. In this case all price impacts of an equilibrium are positive definite, by Theorem 1 of the article, and an equilibrium exists. So there is exactly one.
- *Second theorem.* Let every $V_{N(i)}$ be positive semidefinite, and let at least three traders be active in every exchange, as the article assumes throughout. Then there is at most one solution in which every $\Lambda_i$ is positive definite.

The matrix $V_{N(i)}$ is positive definite exactly if trader $i$ cannot trade the same asset in two exchanges, because the article assumes that no asset can be copied by a combination of the others.

*Third theorem.* Let the covariance matrix of the assets be positive definite, let every aversion to risk be above zero and let at least three traders be active in every exchange. Read both inverses as Moore-Penrose inverses, written with a plus sign. Then the equation below has at most one solution with positive semidefinite price impacts, singular ones included.

$$
\Lambda_i=\left(\left(\sum_{j\neq i}\overline{\left(\alpha_jV_{N(j)}+\Lambda_j\right)^{+}}\right)^{+}\right)_{N(i)}\qquad\text{for every trader }i,
$$

*What it does not say.* It does not say that every market has an equilibrium; see the four exchanges above. The theorems are about equilibria with demands that are linear in the price, as in the article.

*Lean.* Lean checks the uniqueness (at least three traders in every exchange, positive definite covariance of the assets, positive risk aversions, positive semidefinite price impacts) and the four-exchange market without a solution, from equation (15), with standard axioms only. Not formalised: that equation (15) describes the equilibria (Theorem 1(i) and (ii) of the article), that inverting a matrix on a trader's exchanges and then filling with zeros is the Moore-Penrose inverse of the filled matrix, the reading of the outer inverse the same way (footnote 13 is stated for the inner one), the second solution with flat demands, and the general existence condition, which are argued on paper only. Checked by a second AI reviewer; not refereed. The theorems to read are `global_uniqueness_pseudoinverse` and `no_solution_four_exchanges` in [Main.lean](Main.lean). To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/malamud-rostek-2017-uniqueness/Main.lean`.

*Known before.* The model, the equation and the existence of an equilibrium are from Malamud and Rostek. They also show uniqueness when everybody trades in one exchange (Proposition 1), and for almost all parameters that no other equilibrium lies close by (Theorem 1). The way of the first proof is known mathematics: maps that preserve an order and grow less than in proportion have at most one fixed point (Thompson 1963, Krasnosel'skii 1964; there is a book by Lemmens and Nussbaum, 2012). In the second case the map can grow in proportion in some directions, and the condition of three traders in every exchange takes care of these.

*How we searched.* On 26 December 2026 we went through the $173$ works that OpenCitations lists as citing the article, among them the later papers by Rostek and Yoon, by Glebkin and Malamud, and by Chen and Duffie, by title and author. We found no earlier proof and no counterexample. The survey by Rostek and Yoon in the Journal of Economic Literature (2025) and other papers behind paywalls were not read. On 28 December 2026 we found no earlier proof and no counterexample to the existence statement (web search, the free survey by Rostek and Yoon, titles of recent citing works, hexagonmath.org); this is not an exhaustive search.

*The proof.* It is written out for people in [PROOF.md](PROOF.md) (positive definite price impacts) and [PROOF-COMPLETE.md](PROOF-COMPLETE.md) (all price impacts). AI sessions that had no part in the proofs checked them. No human referee has examined them.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
