# 1 + a² is best possible for local optima in a-submodular economies

Definitions and the statement are in CLAIM.md.

## Lower bound

Items t_1, ..., t_m and z; V = m − 1 + a. Agent 1: v1(T) = V if z ∈ T; otherwise |T| if |T| < m and V if |T| = m.
Agent 2: with c the number of items of T other than z, v2(T) = 0 if c = 0 and a + a²(c − 1) otherwise. Both are
monotone with v(∅) = 0.

a-submodularity says that the marginal value of x over A ∪ W is at most its marginal over W plus (a − 1) times
that marginal, that is, at most a times the marginal over W. For agent 1, an item t_i has marginal 1, or a when it
completes all m, over sets without z, and 0 over sets with z (and then over all larger sets). The marginal of z is
V − v1(T), which does not increase with T. For agent 2 an item t_i has marginal a over a set without any t, and a²
otherwise; z has marginal 0.

f: agent 1 holds t_1..t_m, agent 2 holds z; val(f) = V. Moving some t_i to agent 2 gives (m − 1) + a = V. Moving z
to agent 1 gives V + 0 = V. So f is a local optimum. h: agent 1 gets z, agent 2 gets t_1..t_m;
val(h) = V + a + a²(m − 1). Hence val(h)/val(f) = 1 + (a + a²(m − 1))/(m − 1 + a) → 1 + a².

## Not attained for a > 1

Let p_j be the marginal value of item j to its holder in f, and S_i the bundle of agent i.

(i) For a set D, free disposal and a-submodularity (items added one at a time) give
v_i(D) ≤ v_i(S_i) + a Σ_{j ∈ D \ S_i} (v_i(S_i ∪ {j}) − v_i(S_i)), and local optimality bounds each term by p_j.
Weighting by a fractional allocation y gives val(y) ≤ val(f) + a Σ_j p_j.

(ii) For T ⊆ S_i, induction on T gives Σ_{j ∈ T} p_j ≤ a v_i(T) (Lemma 5 of the paper). So Σ_j p_j ≤ a val(f).
If p_{j*} > 0 with j* ∈ S_i, apply this to T = S_i \ {j*} and add p_{j*}:
Σ_{j ∈ S_i} p_j ≤ a v_i(S_i) − (a − 1) p_{j*} < a v_i(S_i).

So Σ_j p_j < a val(f): either some price is positive, by (ii), or all are zero and val(f) > 0. With (i),
val(y) < (1 + a²) val(f).
