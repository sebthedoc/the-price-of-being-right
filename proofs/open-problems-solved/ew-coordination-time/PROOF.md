> Priority note (30 December 2026). Answered earlier by others. A manuscript in the repository [EDGE-Public](https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/cyclic-exponential-weights-moment-transition), of 28 November 2026, claims that the time has finite moments of every order in these games. It is a written proof, without Lean, and we have not checked it. Their bound has another form than ours: it grows more slowly when the starting chance of agreement is small, while ours tends to zero when that chance tends to one. Our answer came later, on 26 December 2026, and our search had missed it. Not counted as solved here.

# The lock-in time of exponential weights in strong coordination games is integrable

Question: D'Andrea, Gensbittel, Renault, *Games played by Exponential Weights Algorithms*, arXiv 2407.06676v2, Section 7, item 3: "Is it possible to have any quantitative estimate to bound T? Is it true that T is integrable?" They write "strict coordination games"; read here as the strong coordination games of their Definition 4 and Theorem 3.

Answer: yes, for every such game, all learning rates and all interior starts, with E[T] <= C (V(Z_0) - V(1)) for the explicit V below; so E[T] <= C' (Z_0 - 1), where 1/Z_0 is the largest probability of any one equilibrium profile at the first step and C' depends on the game and the rates only.

## Setting
n >= 2 players, actions 1..m. g_i(k) = eta_i u_i(k,...,k) > 0. At a stage each player i draws a_i with probability p_i(a_i), independently. Then p_i(k) is multiplied by exp(g_i(k)) and normalised if all the OTHERS played k; if the others were not unanimous, p_i stays.
q_k = prod_i p_i(k). Z = 1/max_k q_k >= 1. (Z is the process used in the proof of their Theorem 3.) Fix the state, let 1 be an action with the largest q_k, q = q_1 = 1/Z.
beta = min (1 - exp(-g_i(k))), A = max (exp(g_i(k)) - 1), C0 = n A (1+A)^(n-1).

## Step 1: Z falls on average when it is large
Let Z1 = 1/q_1, and Z1' its next value; Z' <= Z1'. Then Z1' = Z1 prod_i f_i, with f_i = 1 if the others are not unanimous, f_i = 1 - (1 - p_i(1))(1 - exp(-g_i(1))) if the others all play 1, and f_i = 1 + (exp(g_i(k)) - 1) p_i(k) if the others all play k, k not 1.
Fix a player j. For every profile a,
  prod f_i - 1 <= A(1+A)^(n-1) sum_i sum_{k not 1} 1[a_{-i} all k] p_i(k) - 1[a_{-j} all 1] beta (1 - p_j(1)).
(The factors above 1 have product P with 1 <= P <= 1 + first sum; if a_{-j} is all 1, then prod f <= P f_j <= P - (1 - f_j).)
The mean of 1[a_{-i} all k] p_i(k) is q_k, and that of 1[a_{-j} all 1] is q/p_j(1). Hence
  E[Z'] - Z <= C0 sum_{k not 1} q_k/q - beta (1/p_j(1) - 1).      (1)
Since q_k <= q, and sum_{k not 1} q_k <= 1 - q:
  (1a) E[Z'] - Z <= 2 m C0 (1 - q)  (use sum q_k/q <= m if q < 1/2, <= 2(1-q) if q >= 1/2);
  (1b) if Z >= M := (1 + (m C0 + 1)/beta)^n, some p_j(1) <= M^(-1/n), so E[Z'] - Z <= -1.

## Step 2: a bounded correction near agreement
kappa = 2n/beta. If all play 1 (probability q), then prod f <= f_j for the player j with smallest p_j(1), and 1 - q <= n(1 - p_j(1)), so Z' <= Z(1 - beta(1-q)/n). Hence
  E exp(-kappa Z') >= q exp(-kappa Z)(1 + kappa Z beta (1-q)/n) = exp(-kappa Z)(q + 2(1-q)) = exp(-kappa Z)(1 + (1-q)).      (2)

## Step 3: one function
V(z) = z - K exp(-kappa z), K = (2 m C0 + 1) exp(kappa M). V is increasing. From (1a), (1b), (2), in every state
  E[V(Z')] <= V(Z) - (1 - q).      (3)
U = V(Z) - V(1) >= 0 also satisfies (3). For z >= 1: V(z) - V(1) <= (1 + K kappa)(z - 1).

## Step 4: from the number of misses to the last miss
Call stage t a miss if the profile played is not (k,...,k) with k the action of largest q_k (smallest index in a tie). A miss has conditional probability 1 - q_t. By (3), sum_{s>=t} P(miss at s | past of t) <= U_t, so P(some miss at or after t | past) <= min(1, U_t) <= C (1 - q_t) with C = 2(1 + K kappa): if q_t >= 1/2 then U_t <= (1+K kappa)(1-q_t)/q_t; if q_t < 1/2 then 1 <= 2(1-q_t). Summing over t and using (3) once more,
  sum_t P(some miss at or after t) <= C U_0.
If there is no miss from t on, the same diagonal profile is played for ever from t on: after (k,...,k) q_k does not fall and no other q_l rises, and k stays the smallest index with the largest value. So T <= t, and E[T] = sum_t P(T > t) <= C U_0 < infinity.  QED
