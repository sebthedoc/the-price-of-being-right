# Swap regret and prices under logit demand: proofs and certificate

Date: 2026-12-28. Script: t7_check.py (standard library, about 70 s, one thread, exit 1 on any failure; `--numerics` needs numpy and scipy). Output: t7_check.out.

Read this first. The counterexample below is a mixed logit price game with two consumer types. Its parameters are chosen, not estimated. The games have no pure price equilibrium (proved, cases 1 and 2), only mixed ones. No algorithm is shown to reach the dear outcome: the object is a correlated equilibrium, which no-swap-regret play can approach but need not. At the one published demand estimate we looked at (ketchup), no gap was found, and that finding is numerical, not certified.

Marks on numbers: [C] certified by interval arithmetic with outward rounding, continuous prices; [E] exact rational arithmetic; [F] floating point, not certified. Decimals are rounded from the enclosures; percentages called "at least" are rounded down.

Definition. A correlated equilibrium (CE) of the continuous price game is a joint law of prices such that, for almost every recommended price of a firm, that price maximises the firm's expected profit under the conditional law of the rivals' prices, over all allowed prices. In Theorem A these are all prices p >= 0, in Theorem B all real prices.

The claims are kept apart: Theorem A (counterexample), Theorem B (one CE under multiproduct logit and whole-nest nested logit), and a remark (a contraction criterion).

## Theorem A. A correlated equilibrium above every Nash equilibrium (mixed logit)

### Model

Two single-product firms, zero cost. Consumer types k = 1, 2 with weights w_1 = w, w_2 = 1 - w, price coefficients a = (1, a2), mean utilities d = (0, 2) for each product, outside utility 0. With e_k = exp(d_k - a_k p), f_k = exp(d_k - a_k q), a firm charging p against q earns u(p,q) = p sum_k w_k e_k / (1 + e_k + f_k). Consumer surplus is CS(p,q) = sum_k (w_k / a_k) ln(1 + e_k + f_k).

### Statement

For each of the four parameter sets below, the game with continuous prices has a CE whose expected mean price exceeds that of every Nash equilibrium (NE), mixed ones included, and whose expected consumer surplus is below that of every NE. All entries [C].

| a2 | w | CE mean price | highest NE mean price | price excess at least | extra consumer harm at least | number of NE |
|---|---|---|---|---|---|---|
| 12 | 1/3 | 0.2551767 | 0.2228136 | 14.524% | 4.653% | 3 |
| 10 | 809/2000 = 0.4045 | 0.3848049 | 0.3286311 | 17.093% | 6.895% | 3 |
| 8 | 1017/2000 = 0.5085 | 0.5318783 | 0.4808216 | 10.618% | 5.101% | 1 |
| 7 | 289/500 = 0.578 | 0.4856755 | 0.4587177 | 5.876% | 2.822% | 1 |

Since cost is 0, the price excess is the excess markup. The extra harm is (B_Nash - B_CE) / (CS(0,0) - B_Nash), where B_Nash is the lowest consumer surplus over all NE.

### Proof

Let h(q) be the best price in the high box H and l(q) the best price in the low box L against a sure rival price q. Define D(q) = max over x in L of u(x,q) minus max over y in H of u(y,q).

Facts, all [C]. The boxes are:

| a2 | L | H |
|---|---|---|
| 12 | [0.17373, 0.20016] | [1.16405, 1.23093] |
| 10 | [0.22528, 0.25287] | [1.16431, 1.22808] |
| 8 | [0.32058, 0.34788] | [1.15068, 1.20915] |
| 7 | [0.40557, 0.43336] | [1.11643, 1.17276] |

F1. In every NE and every CE all prices used lie in L or H. For every belief about the rival's price with support in L and H there is a best reply among all prices p >= 0, and every best reply lies in L or H. (For other beliefs a best reply can lie outside: at a2 = 12 the best reply to a sure rival price 0 is about 1.157, below H.) Proof: three rounds of elimination. In a round the rival is restricted to a set R (first all of [0, infinity), then the boxes of the previous round). A piece of own prices is discarded if, for every rival price in R, profit is strictly increasing in own price on the piece, or strictly decreasing on it, or one fixed price earns more than every price in the piece. Each of the three properties survives averaging over a belief supported in R. Prices p >= 3 are discarded by the bound u(p,q) <= sum_k w_k p exp(d_k - a_k p), which decreases for p >= 1 and at p = 3 is below u(1.17, 0) <= u(1.17, q). A discarded price is never a best reply to a belief on R, so in a NE or a CE no firm uses it, and the next round may restrict the rival. The last round proves the claim for every belief on the boxes of the second round, and these contain L and H (checked in the script).

F2. For every rival price in L or H, u is strictly concave in own price on L widened by 0.001 and on H widened by 0.001. Hence expected profit under any belief on L and H is strictly concave on each box.

F3. For rival q in L, du/dq at any own price in L exceeds du/dq at any own price in H. By the envelope theorem D'(q) > 0 on L. D is negative at the bottom of L and positive at the top, so it has exactly one zero q* in L. Put H* = h(q*).

F4. D > 0 on H. l(h) > q* for every h in H. l(x) < x for every x from q* to the top of L. With t = l(q*), u(t,q) > max over y in H of u(y,q) for every q in H (this last statement implies D > 0 on H).

Values:

| a2 | q* | H* | l(q*) |
|---|---|---|---|
| 12 | 0.1785567031 | 1.1685669020 | 0.1757659149 |
| 10 | 0.2335129067 | 1.1688979681 | 0.2271622944 |
| 8 | 0.3315202658 | 1.1547507296 | 0.3218474198 |
| 7 | 0.4121189766 | 1.1220547707 | 0.4088070700 |

Note that q* is not l(q*).

The CE. Let u_p be the derivative in own price and lambda = u_p(q*,H*) / (u_p(q*,H*) - u_p(q*,q*)), which lies in (0,1) because u_p(q*,q*) < 0 < u_p(q*,H*). Recommend

| firm 1 \ firm 2 | q* | H* |
|---|---|---|
| q* | lambda/(2 - lambda) | (1 - lambda)/(2 - lambda) |
| H* | (1 - lambda)/(2 - lambda) | 0 |

* Told H*: the rival charges q* for sure. H* and l(q*) earn the same because D(q*) = 0, and no price earns more (F1).
* Told q*: the rival charges q* with probability lambda, else H*. By the choice of lambda the expected derivative at q* is zero, so q* is the best price in L (F2). The best price in H earns strictly less (margin below). By F1, q* is a global best reply.

The expected mean price is (q* + (1 - lambda) H*) / (2 - lambda).

| a2 | lambda | P(q*,q*) | P(q*,H*) | margin of q* over best high price | CE surplus |
|---|---|---|---|---|---|
| 12 | 0.9161146764 | 0.8452136554 | 0.0773931723 | 0.0003098208 | 0.3690267951 |
| 10 | 0.8070484123 | 0.6765139680 | 0.1617430160 | 0.0005309191 | 0.4031410367 |
| 8 | 0.6783321409 | 0.5132394923 | 0.2433802538 | 0.0004122887 | 0.4430074830 |
| 7 | 0.8844139320 | 0.7927796497 | 0.1036101752 | 0.0000925995 | 0.5019142658 |

Hand check for a2 = 12, w = 1/3 [C]:

| (p, q) | u(p,q) | u_p(p,q) |
|---|---|---|
| (q*, q*) | 0.0563754018 | -0.0064084605 |
| (q*, H*) | 0.0784654174 | 0.0699870302 |
| (H*, q*) | 0.0563844098 | 0 |
| (H*, H*) | 0.0746633026 | 0.0034878865 |

All Nash equilibria. In a NE each firm's strategy is supported on its best replies to the other's strategy. By F1 and F2 each firm therefore uses at most one price in L and at most one in H. So each firm is low only, high only, or mixing, and the cases below exhaust the possibilities.

1. Both low only, q1 and q2. A low best reply earns at least as much as every high price, so D(q_j) >= 0 for both, hence q1, q2 >= q*. Also q1 = l(q2) and q2 = l(q1). By F4, q2 = l(q1) < q1 and q1 = l(q2) < q2. Contradiction.
2. Some firm i is high only, at h. D(h) > 0 by F4, so its rival's best reply to h is low only, q = l(h). For firm i the high price requires D(q) <= 0, so q <= q*. But q = l(h) > q* by F4. Contradiction. So no firm is high only, and with case 1 there is no pure NE.
3. Firm j is low only at q and firm i mixes. Firm i is indifferent between its best low and best high price, so D(q) = 0 and q = q*. Firm i plays l(q*) with probability m and H* otherwise. Firm j's first-order condition at q*, m u_p(q*, l(q*)) + (1 - m) u_p(q*, H*) = 0, fixes m. This is a NE exactly if q* also earns at least as much as every price in H against that mix.

| a2 | m | q* minus best high price against the mix | outcome | mean price | surplus |
|---|---|---|---|---|---|
| 12 | 0.9094805555 | +0.0000091779 | NE (two, one per labelling) | 0.2220952 | 0.3758875 |
| 10 | 0.8021345588 | +0.0000133857 | NE (two) | 0.3235061 | 0.4177633 |
| 8 | 0.6907269625 | -0.0000601653 | no NE | | |
| 7 | 0.8961353063 | -0.0000494048 | no NE | | |

4. Both mix. Firm i's strategy is (x_i, y_i, m_i): x_i in L, y_i in H, m_i the probability of x_i. At such a NE, for both firms, the expected derivative is zero at x_i and at y_i (interior maxima, F2) and expected profit at x_i equals that at y_i. These are six equations in six unknowns. A branch and bound with the Krawczyk test over (L x H x [0,1])^2, with x_1 <= x_2 by symmetry of the firms, discards the whole domain except one cluster, and there proves that there is exactly one solution (the Krawczyk image lies strictly inside the box). The solution is symmetric, since exchanging the firms gives a solution in the same box, and has probabilities strictly between 0 and 1. It is a NE: by concavity x and y are best in their boxes, they earn the same, and by F1 nothing else earns more.

| a2 | low price | high price | probability of low | mean price | surplus |
|---|---|---|---|---|---|
| 12 | 0.177196057 | 1.171786372 | 0.954134296 | 0.2228136 | 0.3757157 |
| 10 | 0.230598753 | 1.175570734 | 0.896258992 | 0.3286311 | 0.4163994 |
| 8 | 0.327823130 | 1.164951202 | 0.817234065 | 0.4808216 | 0.4568473 |
| 7 | 0.410896658 | 1.125355628 | 0.933066741 | 0.4587177 | 0.5101325 |

So the complete list of NE is the solution of case 4 together with the profiles of case 3 where they are NE. Comparing the CE with the highest NE mean price and the lowest NE surplus gives the statement. QED

The inequalities behind the gaps are strict, so we expect them to persist for nearby parameters. No range of parameters has been certified. Nothing is certified for a2 below 7.

### Why a gap needs non-supermodularity

Milgrom and Roberts (Econometrica 58(6), 1990), introduction, p. 1257, on their Theorem 5: the serially undominated set of a supermodular game "has a maximum and minimum element, and ... these elements are Nash equilibria", and it includes "all the correlated equilibria". So in a price game that is supermodular, also after taking logs of profits, no CE can have a mean price above that of the highest pure NE. Our games break this: when the rival raises its price past q*, a firm jumps from the high price down to the low one. We have no example with a pure equilibrium in which a CE beats every NE.

### A finite version in exact numbers

Prices {0.177, 0.179, 1.167}, a2 = 12, w = 1/3. Symmetric payoff matrix U, own price in rows (profit times one million, rounded; [C] that each exact logit profit is within 1/2 of the entry):

| | 0.177 | 0.179 | 1.167 |
|---|---|---|---|
| 0.177 | 56150 | 56449 | 78347 |
| 0.179 | 56139 | 56439 | 78491 |
| 1.167 | 56350 | 56394 | 74635 |

Statement S [E]. Let A be any 3 x 3 real matrix with every entry within 1/2 of U, used by both firms. Then the law P(0.177,0.177) = 15/17, P(0.177,1.167) = P(1.167,0.177) = 1/17 is a CE with mean price 3999/17000 = 0.235235, and every NE has mean price below 0.2300. In particular this holds for the exact logit profits at these three prices.

Proof. Write d31(y) = (Ay)_3 - (Ay)_1 and d12(y) = (Ay)_1 - (Ay)_2 for a rival mix y = (y1, y2, y3). Over the box, d31 has coefficients in [199,201], [-56,-54], [-3713,-3711]; d12 has coefficients in [10,12], [9,11], [-145,-143].

CE. Told 0.177, the rival weights are 15 and 1: the gain over 0.179 is at least 15 x 10 - 145 = 5 > 0, and over 1.167 at least 3711 - 15 x 201 = 696 > 0. Told 1.167, the rival plays 0.177: 1.167 beats 0.177 by at least 199 and beats 0.179 by at least 209.

NE (x, y). If y3 > 201/3912 then d31(y) <= 201 (1 - y3) - 3711 y3 < 0, so x3 = 0. The same holds with x and y exchanged. The mean price of x is 0.177 + 0.002 x2 + 0.990 x3.
Case (a), x3 and y3 both at most 201/3912: each mean price is at most 0.179 + 0.990 x 201/3912 < 0.2299.
Case (b), say x3 > 201/3912. Then y3 = 0, so d12(y) > 0 and x2 = 0. Since x3 > 0 needs d31(y) >= 0, y1 > 0. Then y1 > 0 needs d12(x) >= 0 with x = (1 - x3, 0, x3): 12 (1 - x3) - 143 x3 >= 0, so x3 <= 12/155. The mean price of x is at most 0.177 + 0.990 x 12/155 < 0.2537, that of y at most 0.179, the average below 0.2164. QED

For the rounded matrix U itself, exact support enumeration [E] finds three NE with mean prices 0.2129133 (twice) and 0.2276135, and the law (217/250, 33/500, 33/500) is a CE with mean price 12117/50000 = 0.24234, 6.47 percent higher. That law is not a CE for the unrounded logit profits (one obedience inequality fails by about 2e-8) [C]; use (15/17, 1/17, 1/17) for any statement about logit profits.

Statement S and the 3 x 3 game concern three allowed prices only. Neither law is a CE of the continuous game.

### Grids against continuous prices [F]

The CE of Theorem A is a CE with continuous prices, so no grid error enters. Grid optima overstate the gap: uniform grids of 48, 96, 192 and 384 points give a largest CE mean price of 0.469, 0.342, 0.267 and 0.282, with best off-grid deviation gains of 0.23, 0.063, 0.012 and 0.004 percent of profit. Grids refined inside the price boxes give 0.2703, 0.2631 and 0.2592. That 0.2552 is the largest CE mean price for continuous prices is suggested by these numbers, not proved.

### Dynamics

On a finite grid, if every firm's swap regret per period goes to zero, all limit points of the empirical joint play are CE of the grid game. That set contains points near the CE above and also the Nash equilibria. We do not claim that any algorithm reaches the dear CE, and none was simulated.

## Theorem B. Multiproduct logit and whole-nest nested logit have one CE

### Credit

For single-product firms this is, in substance, in Milgrom and Roberts (1990). Introduction, p. 1258: "we show that there can be only one symmetric pure strategy Nash equilibrium in the arms race game described in Section 4 and only one pure strategy Nash equilibrium in the (possibly asymmetric) Bertrand pricing games with linear, logit, or CES demand. It then follows that these games possess no other equilibria (whether symmetric or asymmetric, mixed or pure, Nash or correlated)". Their logit application (Section 4, application (2), pp. 1271-1272) is D_n = k_n / sum_j k_j exp[lambda (p_n - p_j)], one price coefficient lambda < 0 for all firms, prices in [c_n, pbar]; p. 1272: "Hence, the original Bertrand game has a unique equilibrium and is actually dominance solvable". The passage does not state an outside good, firm-specific price coefficients or unbounded prices; those follow by the same argument and are not a new idea.

For the symmetric logit duopoly (one product each, the same quality and cost, outside good allowed) on any finite price grid with step at most eps that contains the Nash price, Nisan and Zerah (arXiv 2606.01275, Theorem 5 and Corollary 3) show that only prices within 2 eps of the Nash price survive iterated strict dominance, so play without internal (swap) regret settles there.

The reduction of a multiproduct firm to one number is that of Nocke and Schutz (Econometrica 86(2), 2018). We read a draft dated 20 December 2017, not the published article. Its Section 3.1, p. 8, gives the "common iota-markup property": "there exists a scalar mu_f, which we call firm f's iota-markup, such that (pk - ck)/pk iota_k(pk) = mu_f for every k in f". Footnote 9 there begins: "The fact that a firm optimally sets the same absolute markup (possibly adjusted by a price-sensitivity parameter) over all its products when demand is of the (nested) MNL type, and the same relative markup ...". They work with Nash equilibrium. What is added here is that the property holds at a best reply to any belief, which carries the result to correlated equilibria.

### Statement

Firms i each own whole nests g (plain logit is sigma = 1). Demand s_j = (e_j / D_g) D_g^sigma_g / (1 + sum_h D_h^sigma_h), with e_j = exp((v_j - a_i p_j)/sigma_g), D_g the sum of e_j over the nest, sigma_g in (0,1]. The price coefficient a_i > 0 may differ between firms but not between products of one firm. Product costs c_j are arbitrary; prices are continuous, with no cap and no floor. There is an outside good with utility 0 (the 1 in the denominator). The numbers of firms, nests and products are finite, each firm has at least one nest and each nest at least one product. Then the game has exactly one CE, the point mass at its Nash equilibrium. The same holds when prices are restricted to p >= 0 and all costs are at least 0.

### Proof

1. Fix firm i and any belief about rivals. Let A >= 0 be the rivals' (random) sum of D^sigma, m_j = p_j - c_j, N = sum over own nests of D_g^(sigma_g - 1) sum_{j in g} m_j e_j, H = sum over own nests of D_g^sigma_g, and F(m) = E[N/(1 + H + A)].
2. Raising all negative markups to 0 raises F, strictly if some markup was negative, so every maximiser has m >= 0. Indeed the terms with m_j < 0 become 0, and each term with m_j > 0 is a markup times the product's share, which rises when other own prices rise.
3. For m >= 0, D_g^(sigma - 1) e_j <= e_j^sigma, so N <= sum_j m_j exp(v_j - a_i p_j), which is bounded. Let M_i be the supremum of N/(1 + H + A) over m >= 0 and A >= 0; it is finite.
4. Differentiating (with a = a_i, sigma = sigma_g), dF/dp_j = e_j D_g^(sigma - 1) E[1/(1 + H + A)] {1 - (a/sigma) m_j + (a/sigma)(1 - sigma) mbar_g + a K}, where mbar_g is the e-weighted mean markup in the nest and K = E[N/(1 + H + A)^2] / E[1/(1 + H + A)]. K is a weighted average of N/(1 + H + A), so 0 <= K <= M_i when m >= 0.
5. If m_j is the largest markup in its nest then mbar_g <= m_j, so the brace is at most 1 + a M_i - a m_j, negative once m_j > M_i + 1/a. So lowering such a markup raises F, and the maximum over the compact box [0, R]^n, R > M_i + 1/a, is a maximum over all m >= 0. At m_j = 0 the brace is positive. So a maximiser exists and is interior.
6. At any maximiser the brace vanishes: m_j = sigma (1/a + K) + (1 - sigma) mbar_g. Averaging over the nest gives mbar_g = 1/a + K, so every m_j = 1/a_i + K, the same in all nests of the firm.
7. So almost every recommended price vector in a CE has a common markup mu_i = 1/a_i + K_i with 0 <= K_i <= M_i, and the CE is a CE of the reduced game in which firm i picks mu_i and earns pi_i = mu_i s_i, s_i = T_i exp(-a_i mu_i) / (1 + sum_k T_k exp(-a_k mu_k)), with T_i the sum over own nests of (sum_{j in g} exp((v_j - a_i c_j)/sigma_g))^sigma_g. Its support lies in the compact box B_0 = product of [1/a_i, 1/a_i + M_i].
8. d ln pi_i / d mu_i = 1/mu_i - a_i (1 - s_i). It decreases in mu_i and increases in every rival markup, so the best reply b_i is single valued and increasing.
9. Let x_i = a_i mu_i. Implicit differentiation of 1/x_i = 1 - s_i gives dx_i/dx_k = s_i s_k / (1/x_i^2 + s_i (1 - s_i)) for k != i. The sum over k is s_i (1 - s_i - s_0) / (1/x_i^2 + s_i (1 - s_i)) < 1, where s_0 is the outside share. On a compact box it is bounded away from 1, so the best reply map is a contraction in the maximum norm of x.
10. Let all recommendations lie in a box B inside B_0, starting with B = B_0. A markup above b_i(upper corner of B) is beaten by b_i(upper corner) against every rival profile in B, since pi_i falls beyond the best reply, hence also in expectation. So it is not recommended. The same holds below b_i(lower corner). So recommendations lie in the box [b(lower), b(upper)]. Iterating the contraction leaves one point. The markup profile is therefore that point, and prices are cost plus markup. The point mass there is a NE, hence a CE. QED

Not covered: nests shared between firms, price coefficients that differ between products of one firm, random coefficients, capacities and price caps.

## Remark. A contraction criterion

This is the usual dominance-solvability argument under diagonal dominance, written out so that nothing has to be cited. It is not offered as new.

Statement. Single-product firms, continuous prices, smooth bounded profits, and a box K of prices that contains all best replies to all beliefs. Suppose that for every rival profile in K, u_i(., q) strictly increases up to a single maximiser b_i(q) > 0 and strictly decreases after it, and that there are weights v_i > 0 such that at (b_i(q), q) one has d2u_i/dp_i2 < 0 and sum_{j != i} |d2u_i/dp_i dp_j| v_j < |d2u_i/dp_i2| v_i. Then there is exactly one CE.

Proof. By the implicit function theorem db_i/dq_j = -(d2u_i/dp_i dp_j) / (d2u_i/dp_i2). With compactness, the map p -> (b_i(p_{-i})) is a contraction of K in the norm max_i |p_i|/v_i. Let every recommendation lie in a box B inside K, starting with B = K, and let lo_i and hi_i be the minimum and maximum of b_i over B. For p > hi_i and every rival profile in B, u_i(p,q) < u_i(hi_i,q), so the same holds in expectation and p is not recommended. Likewise p < lo_i. The boxes shrink to the fixed point of the contraction. QED

Consequence for mixed logit with a common price coefficient. Single-product firms, segments k with weights w_k, shares s_ik = exp(U_ik - g_i p_i) / (1 + sum_j exp(U_jk - g_j p_j)), where g_i > 0 is the same in every segment (it may differ between firms), costs c_i >= 0, prices in [0, P_i] with P_i >= c_i + 1.5/g_i =: pbar_i, and s_ik < 1/3 for every k when firm i charges pbar_i and every rival j charges P_j. Then there is exactly one CE. (P_i = infinity is allowed if the condition holds with the rivals left out of the denominator.)

Proof. Own share falls in own price and rises in rival prices, so s_ik < 1/3 whenever p_i >= pbar_i. Put x = g_i (p_i - c_i). Then du_i/dp_i = sum_k w_k s_ik [1 - x (1 - s_ik)]. For p_i >= pbar_i, x (1 - s_ik) > 1.5 x 2/3 = 1, so the derivative is negative; below cost it is positive. So best replies lie in [c_i, pbar_i]. There x <= 1.5 and
d2u_i/dp_i2 = -g_i sum_k w_k s_ik (1 - s_ik) [2 - x (1 - 2 s_ik)] < 0,
d2u_i/dp_i dp_j = sum_k w_k g_j s_ik s_jk [1 - x (1 - 2 s_ik)].
Since x (1 - 2 s_ik) < 1.5, |1 - x (1 - 2 s_ik)| < 2 - x (1 - 2 s_ik). With sum_{j != i} s_jk < 1 - s_ik this gives sum_{j != i} |d2u_i/dp_i dp_j| / g_j < |d2u_i/dp_i2| / g_i. Profit is increasing below cost, concave on [c_i, pbar_i] and decreasing above. Apply the statement with v_i = 1/g_i and K = product of [c_i, pbar_i]. QED

Related: Aksoy-Pierson, Allon and Federgruen (Management Science 59(8), 2013) prove uniqueness of the pure Nash equilibrium for mixed logit with a price term common to all segments, under a one-third share condition. Their dominance inequality is stated as an assumption (equation 19: "We assume, without loss of essential generality, that for all market segments k = 1,...,K: |dS_jk/dp_j| >= sum_{m != j} dS_jk/dp_m"). So the step concerned is an explicit hypothesis in the journal article. The direct proof above needs no cited step either way. It does not cover segment-specific price coefficients, as in Theorem A or the ketchup estimate.

## Swap regret cannot be replaced by external regret

Nisan and Zerah (arXiv 2606.01275), Section 3, p. 7, Theorem 1': "Consider the normalized Bertrand Logit game (alpha = 0, c = 0, mu = 1). For any target price V > p*, where p* is the competitive duopoly equilibrium price (of the continuous Bertrand game), there exists a Coarse Correlated Equilibrium (CCE) that is supported on strategies where both agents always bid a price pi >= V." That game has no outside option. So coarse correlated equilibria (external regret) do not pin prices down even in plain logit, while by Theorem B correlated equilibria (swap regret) do in the logit games it covers.
