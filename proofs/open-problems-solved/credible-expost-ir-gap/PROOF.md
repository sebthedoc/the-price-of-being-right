# Proof

## The thought
A seller who is bound to the rules can threaten the buyer with a deal that is bad for the seller too. If the buyer claims to like both goods equally, a seller with costs (3, 5) hands over good 2 for 4, at a loss of 1. That keeps the first buyer type honest, since good 2 is worth only 2 to them. But a seller who is not bound will rather pretend to have the other costs and hand over good 1. And because the buyer may walk away from any loss, the loss of the seller cannot be made good by a higher price in just that case.

## With commitment: 2
| Buyer names | Seller type (2, 7) | Seller type (3, 5) |
|---|---|---|
| type (6, 2) | good 1 for 6 | good 1 for 6 |
| type (4, 4) | good 1 for 4 | good 2 for 4 |

Every honest buyer ends with exactly 0. The first type, naming the second, gets (6 - 4)/2 + (2 - 4)/2 = 0. The second type, naming the first, gets 4 - 6 < 0. The seller earns (4 + 3 + 2 - 1)/4 = 2.

## Every credible protocol: at most 11/6
Take any protocol, and write x_ik(1), x_ik(2) for the expected shares of the goods and p_ik for the expected payment when buyer type i and seller type k both keep to it. Then

- participation: r_ik = v_i · x_ik - p_ik >= 0;
- the first buyer type does not gain by the plan of the second: A >= 0, where A is the average over k of r_1k less the average over k of v_1 · x_2k - p_2k;
- the second seller type does not gain by the plan of the first: C >= 0, where C is the average over i of (p_i2 - c_2 · x_i2) - (p_i1 - c_2 · x_i1).

Multiply out: the following is an identity in all the variables.

profit + r_12/6 + r_21/3 + r_22/2 + A/3 + C/6
= (3/4) x_11(1) + x_12(1) + (1/12) x_21(1) - x_11(2) - x_12(2) - (1/3) x_21(2).

All terms added to the profit are at least 0, and all shares lie between 0 and 1. So the profit is at most 3/4 + 1 + 1/12 = 11/6. ∎

## The bound is reached under the weakest meaning
Buyer type 1: good 1, for 14/3 from seller type 1 and for 6 from type 2. Buyer type 2: good 1 for 4 from seller type 1, and one third of good 2 for 4/3 from type 2. All the conditions above hold, and the profit is 11/6. A seller who could also misstate the type after hearing the buyer would not keep to this table, so under a stronger meaning the best may be lower.

# Second example: both sides protected (`BothSides.lean`)
Buyer values (3, 7) and (7, 4), seller costs (2, 5) and (1, 6), all types equally likely.

## With commitment: 33/8
| Buyer names | Seller type (2, 5) | Seller type (1, 6) |
|---|---|---|
| type (3, 7) | (1/2, 1) for 17/2 | (1, 1) for 10 |
| type (7, 4) | (1, 0) for 7 | (1, 0) for 7 |

Every honest buyer ends with exactly 0. The first type, naming the second, gets 3 - 7 < 0. The second type, naming the first, gets (7/2 + 4 - 17/2)/2 + (11 - 10)/2 = 0. The seller's surplus is 5/2, 3, 5 and 6 in the four cases, never a loss, and 33/8 on average.

## Every credible protocol in which the buyer never loses: at most 65/16
With r_ik as above, let A' be what the second buyer type loses on average by the plan of the first, and C' what the first seller type loses on average by the plan of the second. Both are at least 0, and

profit + (15/32) r_11 + (7/32) r_12 + (9/32) r_21 + (1/32) r_22 + (3/16) A' + (1/4) C'
= (33/32) x_11(2) + (9/32) x_12(2) + (15/8) x_21(1) + (7/8) x_22(1) - (3/8) x_21(2) - (3/8) x_22(2).

All shares lie between 0 and 1, so the profit is at most 33/32 + 9/32 + 15/8 + 7/8 = 65/16. The seller's own protection is not used. ∎

## The bound is reached
The menu (3/4, 1) for 37/4 or (1, 0) for 7, the same for both seller types, meets every condition, with no loss on either side, and gives 65/16. The seller has nothing to misstate, so the bound is reached under every meaning of credibility.

## Only the seller is protected ([SellerIR.lean](SellerIR.lean))

The buyer values the good at $9$ or $5$, the seller's cost is $0$ or $8$, all equally likely. The seller never ends with a loss, and the buyer takes part if this pays on average. A bound seller offers: to a buyer who says $9$, the whole good for $6$ if the cost is $0$ and for $8$ if it is $8$; to a buyer who says $5$, the whole good for $5$ if the cost is $0$ and no trade if it is $8$. This earns $11/4$. Under credible rules the most is $75/28$: once the buyer has said $9$, a seller of either cost who hands over the whole good must ask the same price, at least $8$, while such a buyer can be asked only $7$ on average. The bound is reached when the row for $9$ is: the good for $40/7$ if the cost is $0$, and the good with chance $5/7$ for $40/7$ if it is $8$.
