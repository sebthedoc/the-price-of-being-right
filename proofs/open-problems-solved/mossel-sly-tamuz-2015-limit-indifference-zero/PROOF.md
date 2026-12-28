# Problem 142: nobody stays undecided for ever, on every strongly connected network

Source: Mossel, Sly, Tamuz, Strategic Learning and the Topology of Social Networks, arXiv 1209.5527v2, Section 5: "a reasonable conjecture is that the probability that B^i_infinity = {0,1} is zero, but we are not able to prove this."

What Lean checks, and what it does not: [Main.lean](Main.lean) defines the equilibrium and proves the conjecture for finite networks with pure strategies (`conjecture_of_equilibrium`, `common_limit_action_of_equilibrium`), for finite networks with mixed strategies (`conjecture_mixed_of_equilibrium`) and for countably infinite networks (`conjecture_countable_of_equilibrium`). Theorem E.3 of the article is proved in the file, with the repair (`theorem_E3`). One theorem of the article is assumed: Theorem 5.1, that all take the same actions infinitely often (the hypothesis `h51`). That equilibria exist is taken from the article; Lean shows only that the equilibrium assumption can be met where nobody observes anybody else. Lean 4.36.0 with Mathlib accepts the file (28 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. The repair of Theorem E.3 described below is checked in Lean as well.

## Setting (the article's Section 4)

S is 0 or 1 with probability 1/2 each. Given S, the signals W_i are i.i.d. with law mu_S; mu_0 and mu_1 are mutually absolutely continuous; the private belief I_i = P(S=1 | W_i) has a non-atomic law. Each agent i observes the actions of the finite set N(i), which contains i. Strategies may be mixed; the random strategies Q_i are independent of each other and of (S, W). Put L_i = log(dmu_1/dmu_0)(W_i), the log odds of I_i. F_i is all that i ever learns (own signal, own strategy, the actions observed), and B_i = argmax P(S=s | F_i). C_i is the set of actions i takes infinitely often.

## Beliefs in place of signals

The article's information is F_i = sigma(I_i, Q_i, observed actions) (p. 12), and strategies depend on I_i (p. 10). So sigma(W_j) need not lie in F_j. In the Lemma and Theorem read W_j := L_j = log(I_j/(1-I_j)). Given S these are independent, and L_j is the log likelihood ratio of its own law. E is a function of (L, Q) by induction on time. F_j may be completed, so that E in F_j up to null sets is enough.

## A step of the article's Theorem E.3 (pp. 27-29)

Claim E.1 sets Y_t = log ratio of P[A^N(i)_[0,t) | A^i_[0,t), Q^i, S] and states P[A^N(i) | I_i, Q^i, S] = P[A^N(i) | A^i, Q^i, S]. Since i is in N(i) and i's actions depend on the others' actions, conditioning on A^i is not the same as conditioning on I_i, and the equality fails in general. Repair: for a history h of N(i) let g_s(h) be the probability, given S = s, that the agents other than i produce h on N(i)\{i} when i's actions are fixed to h_i. Their signals and strategies are independent of (I_i, Q_i) given S, so
P[h | I_i, Q_i, S=s] = 1{i plays h_i on h} g_s(h).
Hence Z_t = Z_0 + Y_t with Y_t = log g_1/g_0. Y_t converges because Z_t does, and on {A^i = a} its limit is a function of (a, the others' signals and strategies). The rest of the proof of E.3 is unchanged. It needs finite out-degrees, not strong connectivity.

## Lemma (no network, no equilibrium)

Let finitely many agents j = 1..n have signals as above (conditionally independent given S is enough; the laws may differ). Let Q be randomness independent of (S, W), and F_j sigma-fields with sigma(W_j) inside F_j inside sigma(W, Q). Let E be an event, a function of (W, Q), such that for every j: E belongs to F_j and P(S=1 | F_j) = 1/2 on E. Then L_1 + ... + L_n = 0 almost surely on E. If some L_j is non-atomic given S, then P(E) = 0.

Proof. Write s = 2 S - 1. For every bounded F_j-measurable g,
E[1_E g s] = E[1_E g (2 P(S=1|F_j) - 1)] = 0. (1)

Integrability. Take g = min(|L_j|, m) 1{L_j < 0}. By (1) the expectation of g on E with S=0 equals that with S=1, so E[1_E g] = 2 E[1_E g 1{S=1}] <= E_mu1[min(|L_j|,m) 1{L_j<0}] <= E_mu0[e^{L_j} |L_j| 1{L_j<0}] <= 1/e. The same with L_j > 0 and S = 0 gives a bound E_mu1[e^{-L_j} L_j 1{L_j>0}] <= 1/e. Let m grow: E[1_E |L_j|] <= 2/e.

So (1) holds with g = L_j (truncate and use dominated convergence). Summing over j, with T = L_1 + ... + L_n:
E[1_E T s] = 0.
1_E and T are functions of (W, Q), and E[s | W, Q] = tanh(T/2), because the signals are conditionally independent. Hence
E[1_E T tanh(T/2)] = 0.
The function t tanh(t/2) is positive except at t = 0. So T = 0 almost surely on E. Given S and the other signals, T = 0 fixes L_j to one value, which has probability zero if L_j is non-atomic. QED

## Theorem (the conjecture)

Let the network be strongly connected, finite or countably infinite, and let the strategies be an equilibrium. Then P(B_i = {0,1}) = 0 for every agent i.

What is used from the article, none of it assuming the conjecture: Theorem 5.2 (C_i inside B_i, Rosenberg, Solan and Vieille), Theorem 5.1 (all C_i are equal) and Theorem E.3 (B_i = C_i).

Proof. By E.3 and 5.1 the events {B_i = {0,1}} and {C_j = {0,1}}, for all j, coincide up to null sets. Call it E. It belongs to every F_j, because j knows the own actions. On E both actions are taken infinitely often by j, so both are in B_j (5.2), that is P(S=1 | F_j) = 1/2.

Finite network: the Lemma gives P(E) = 0.

Countably infinite network: take agents j = 1, 2, ... As above E[1_E s L_j] = 0 (the integrability bound holds for each j), so E[1_E Z_N] = 0 for Z_N = s (L_1 + ... + L_N)/N. Given S=1 the s L_j are i.i.d. with mean E_mu1[L], in (0, infinity]; given S=0 with mean -E_mu0[L], in (0, infinity]. Both are positive because mu_0 differs from mu_1 (the belief is non-atomic). The negative parts of s L_j are i.i.d. and integrable (mean at most 1 + 1/e), so their averages are uniformly integrable, and by the strong law Z_N tends to a positive limit, possibly infinite. Fatou's lemma, applied to Z_N plus the average of the negative parts, gives 0 = liminf E[1_E Z_N] >= E[1_E lim Z_N]. Hence P(E) = 0. QED

## Corollary

On every strongly connected network and in every equilibrium, almost surely there is one action that every agent takes from some time on (each agent from its own time). Reason: C_i = B_i is a single action, the same for all. The article notes, before this, that Theorem 5.1 does not exclude that no agent converges.

## Where the conditions bite

- Atoms: two agents with opposite binary signals of equal strength have T = 0 with positive probability. The conjecture needs non-atomic beliefs.
- Conditional independence: with S = X xor Y for two fair bits X, Y, each belief is 1/2 while the pooled information decides S.
- E must be known to everybody. Strong connectivity provides this.

## Not covered

Networks that are not strongly connected. There the common event comes only for a group that all observe each other through paths. For a group that observes nobody outside it, and for a single agent observing others whose actions settle, the same proof applies. In general the members of a group may observe different outsiders whose actions are correlated, and the sum in the Lemma no longer gives the pooled log odds.

## The idea in one line, and where it comes from

The test functions are the agents' own log odds; their sum has the sign of the posterior minus 1/2. This is the pattern of the dual criterion for separable securities, Theorem 7 of Ostrovsky, Information Aggregation in Dynamic Markets with Strategic Traders, Econometrica 80 (2012), page 2614, which the author traces to DeMarzo and Skiadas (1998, 1999). That criterion is stated there for finitely many states of information.
