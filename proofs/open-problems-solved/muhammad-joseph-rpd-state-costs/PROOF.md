> Priority note (30 December 2026). Earlier work: I-Wei Tseng, https://zenodo.org/records/25175446 (14 December 2026), proves lambda_3 = (T - R)/2 when T + S - 2P <= 2(T - R) (we read the record). The second conjecture, on the Nash threshold, was proved in Lean on 4 December 2026, https://github.com/incrediblecrab/armchair-mathematics (results/prisoners-dilemma-state-cost-threshold), so it is not open. What remains ours: the bound lambda <= (T - R)/n for every non-defection semi-perfect equilibrium, and with it lambda_3 = (T - R)/2 in the rest of the regular regime, T + S - 2P > 2(T - R), for which we found no earlier proof.

# Equilibrium Thresholds in the Repeated Prisoner's Dilemma with State Costs (arXiv:2611.36033v1)

Target: `muhammad-joseph-rpd-state-costs` from `swarm6/scout-helium/TARGETS14.md`.
Paper: Omar Muhammad and Amrit Mahendra Joseph, "Equilibrium Thresholds in the Repeated Prisoner's Dilemma with State Costs", arXiv:2611.36033v1 (cs.GT, 26 November 2026).

## 1. Summary

We resolve the first open conjecture of Muhammad and Joseph (2026) affirmatively with a short, elementary, Lean-4-ready proof:

Theorem 1 (Exact value of lambda_3). For all Prisoner's Dilemma payoffs T > R > P > S with 2R > T + S, any non-defection semi-perfect equilibrium (SPE) at state cost lambda > 0 with machine size n >= 2 satisfies

    lambda <= (T - R) / n.

Consequently, in the regular regime 2P <= R + S (where T > R implies 2P <= R + S < T + S, so T + S > 2P holds automatically and T + S <= 2P is vacuous), we have lambda_3 = lambda_alt = (T - R)/2.

In fact, the upper bound lambda <= (T - R)/n holds without assuming 2P <= R + S; when 2P > R + S, it combines with Proposition 6 to give lambda <= min{(T - R)/n, (T + S)/2 - P} for every non-defection SPE of size n >= 2.

The second conjecture, lambda_4 = max{lambda_2, lambda_alt} for Nash equilibrium (NE) in the regular regime 2P <= R + S, was proved in Lean by others (see the priority note above); it is not proved here. Exhaustive computational checks over all 3-state Moore machines across 67 regular payoff matrices and targeted 4-state searches found zero counterexamples.

## 2. Literature and Status Check (through 29 December 2026)

- arXiv API query for `2611.36033` and `"repeated prisoner" AND "state costs"` returns only `arXiv:2611.36033v1` (submitted 26 November 2026). No v2 or follow-up arXiv preprint exists.
- Zenodo search returned record `24980910` (Henry Chan Jung, "Finite equilibrium tests for the repeated Prisoner's Dilemma with state costs", 9 December 2026, `https://zenodo.org/records/24980910`). That note reports exact rational tests on transition completions of the opponent words `DDCC`, `DDDCCC`, and `DCCDDC` at `(T, R, P, S) = (100, 99, 20, 0)`, plus canonical 3-state and 4-state reset checks. It explicitly states: "The threshold equalities for arbitrary finite machines remain open here."
- No proof or counterexample to either conjecture was found elsewhere in the search results.

## 3. Verbatim Definitions and Conjectures from arXiv:2611.36033v1

- Payoffs: T > R > P > S and 2R > T + S, with actions C (cooperate) and D (defect).
- Moore machine: M_i = <Q_i, q_i^0, sigma_i, mu_i>, with sigma_i : Q_i -> {C, D}, mu_i : Q_i x {C, D} -> Q_i, size |M_i| = |Q_i|. Utility is U_i(M_1, M_2) = pi_i(M_1, M_2) - lambda |M_i|, where pi_i is the long-run average payoff over the eventual joint cycle.
- Semi-perfect equilibrium (Definition 2, p. 2): neither player can increase utility by replacing their machine at any period t >= 1 along the induced play, while the opponent continues from its current state (each player retains full state set |M_i| in the continuation game).
- Thresholds (p. 3):
  - lambda_2 = sup{lambda >= 0 : an NE yields (R, R)}, solved exactly in Proposition 4.
  - lambda_3 = sup{lambda >= 0 : an SPE yields v != (P, P)}.
  - lambda_4 = sup{lambda >= 0 : an NE yields v != (P, P)}.
- Alternator threshold (Proposition 7, p. 6): lambda_alt = min{(T - R)/2, (T + S)/2 - P}, which equals (T - R)/2 in the regular regime 2P <= R + S.
- Proven bounds (Proposition 8, p. 6): in the regular regime with T + S > 2P,
  lambda_alt <= lambda_3 <= (T + S)/2 - P, and max{lambda_2, lambda_alt} <= lambda_4 <= R - P.
- Conjectures (Section 5, p. 7): "lambda_3 = lambda_alt and lambda_4 = max{lambda_2, lambda_alt} across five tested payoff parametrizations satisfying 2P <= R + S. ... Establishing these conjectures for machines of arbitrary size remains open."

## 4. Proof of Theorem 1 (lambda_3 = lambda_alt)

Assume T > R > P > S and 2R > T + S. Let (M_1, M_2) be any non-defection SPE at cost lambda > 0. By Lemma 2 and Lemma 3(iii) of the paper, |M_1| = |M_2| = n for some n >= 2, and each machine maximizes game payoff against the other in every continuation along the equilibrium play.

### Step 1: Single n-cycle on {(C, D), (D, C)}

By Proposition 6 (citing Rubinstein 1986, Propositions 1-2), every outcome in the eventual joint cycle belongs to {(C, D), (D, C)}. Start the pair at a state pair (q_1^*, q_2^*) inside this eventual joint cycle. By Definition 2, (M_1(q_1^*), M_2(q_2^*)) is an NE at cost lambda > 0.

Every state of M_1 must be visited along the eventual joint cycle: if some state q of M_1 were never visited from (q_1^*, q_2^*), deleting q (and redirecting transitions into q arbitrarily) would preserve the exact play and payoff against M_2(q_2^*) while strictly reducing cost by lambda.

Along the eventual joint cycle, whenever M_1 is in state q it outputs sigma_1(q), so M_2 must output the opposite action ~sigma_1(q). Thus M_1's transition along the cycle is given by the deterministic map next(q) = mu_1(q, ~sigma_1(q)), independent of M_2's state. Since the periodic orbit of q_1^* under next visits all n states of M_1, it must be a single cycle of length n.

Label the states of M_1 along this cycle as 0, 1, ..., n - 1 (identified with Z/nZ), with action w[k] = sigma_1(k) in {C, D}, on-path transition mu_1(k, ~w[k]) = k + 1 mod n, and off-path transition off(k) = mu_1(k, w[k]) in Z/nZ.

### Step 2: Choosing the player with c <= d

Let c = |{k in Z/nZ : w[k] = C}| and d = |{k in Z/nZ : w[k] = D}|, so c + d = n. We must have c >= 1 and d >= 1: if c = 0 then M_2 earns S < P and profitably deviates to M_D; if d = 0 then M_1 earns S < P and profitably deviates to M_D.

Since M_1 and M_2 play complementary actions at every step of the cycle, the sum of their C-counts equals n (and the same argument in Step 1 applies to M_2). Swapping players if necessary, assume without loss of generality that c <= d. Player 2's equilibrium game payoff is

    v_2 = (c T + d S) / n.

Since c >= 1, d >= 1, c <= d, and 2R > T + S, we have

    S < v_2 <= (T + S) / 2 < R < T.

Because every state k of M_1 is visited on the equilibrium cycle, Lemma 2 implies that no finite replacement machine for player 2 earns strictly more than v_2 against M_1(k).

### Step 3: Cyclic potential

Define shifted on-path stage payoffs for player 2 by

    a(k) = T - v_2  if w[k] = C,
    a(k) = S - v_2  if w[k] = D.

Note that a(k) > 0 when w[k] = C, a(k) < 0 when w[k] = D, and

    sum_{k in Z/nZ} a(k) = c(T - v_2) + d(S - v_2) = n v_2 - n v_2 = 0.

Define the cyclic potential Phi : Z/nZ -> R by Phi(0) = 0 and Phi(k + 1) - Phi(k) = a(k) for all k in Z/nZ. This is well-defined because the sum of a(k) over Z/nZ vanishes.

Choose k^* in Z/nZ maximizing Phi(k^*), and set i^* = k^* - 1 mod n. Then

    a(i^*) = Phi(k^*) - Phi(k^* - 1) >= 0,

which forces w[i^*] = C.

### Step 4: The off-path target j^* = off(i^*) must output D

Let j^* = off(i^*). For any j in Z/nZ, let dist(j, i^*) in {0, 1, ..., n - 1} be the unique integer such that j + dist(j, i^*) = i^* mod n, and let [j, i^*) denote the cyclic interval {j, j + 1, ..., i^* - 1} of length dist(j, i^*) (empty if j = i^*).

Consider the walk in M_1's response graph starting at i^* that plays C at i^* (earning R and jumping to j^*) and then plays ~w[k] along k in [j^*, i^*) (returning to i^*). This is a simple cycle C_short of length L_short = 1 + dist(j^*, i^*) in {1, ..., n}. Its shifted payoff sum relative to v_2 is

    W(C_short) = (R - v_2) + sum_{k in [j^*, i^*)} a(k)
               = (a(i^*) - (T - R)) + (Phi(i^*) - Phi(j^*))
               = Phi(i^* + 1) - Phi(j^*) - (T - R),

where we used w[i^*] = C (so a(i^*) = T - v_2) and telescoping of Phi.

Suppose for contradiction that w[j^*] = C. Then Phi(j^* + 1) - Phi(j^*) = a(j^*) = T - v_2. Because k^* = i^* + 1 maximizes Phi, we have Phi(j^* + 1) <= Phi(i^* + 1), and therefore

    Phi(i^* + 1) - Phi(j^*) >= Phi(j^* + 1) - Phi(j^*) = T - v_2.

Substituting into the expression for W(C_short) yields

    W(C_short) >= (T - v_2) - (T - R) = R - v_2 > 0.

Hence the average payoff of C_short is v_2 + W(C_short) / L_short > v_2. A cyclic machine following C_short uses L_short <= n states and strictly improves player 2's game payoff against M_1(i^*), contradicting Lemma 2. (When j^* = i^*, this machine is simply M_C, earning R > v_2.)

Thus w[j^*] = D.

### Step 5: State-saving merger deviation M'

Since w[i^*] = C and w[j^*] = D, we have j^* != i^*. Let L = 1 + dist(j^*, i^*), so 2 <= L <= n, and let s = n + 1 - L = dist(i^*, j^*), so 1 <= s <= n - 1. Notice that

    L * s - n = L(n + 1 - L) - n = (L - 1)(n - L) >= 0,

so L * s >= n.

We construct a Moore machine M' with exactly L - 1 = n - s states that follows C_short against M_1(i^*) by merging the responses to i^* and j^* into a single state q^*:

- State q^* outputs sigma'(q^*) = C, with transitions mu'(q^*, C) = q^* and mu'(q^*, D) = q_{j^*+1} (identifying q_{i^*} with q^* when L = 2, in which case M' is simply M_C).
- If L >= 3, add L - 2 distinct states q_k for k in {j^* + 1, ..., i^* - 1} (mod n), with output sigma'(q_k) = ~w[k] and transitions mu'(q_k, C) = mu'(q_k, D) = q_{k+1} (identifying q_{i^*} with q^*).

The total number of states is |M'| = 1 + (L - 2) = L - 1 = n - s. Tracing (M'(q^*), M_1(i^*)):

- At t = 0, the pair is (q^*, i^*): M' plays C, M_1 plays w[i^*] = C, player 2 receives R, M_1 moves to off(i^*) = j^*, and M' stays at q^*.
- At t = 1, the pair is (q^*, j^*): M' plays C, M_1 plays w[j^*] = D, player 2 receives S, M_1 moves to j^* + 1, and M' moves to q_{j^*+1} (which is q^* if L = 2).
- For t = 2, ..., L - 1 (if L >= 3), the pair visits (q_k, k) with k = j^* + 1, ..., i^* - 1 in order: M' plays ~w[k], M_1 plays w[k] and advances to k + 1, and M' advances to q_{k+1}.
- At t = L, the pair returns to (q^*, i^*).

The joint play is purely periodic with period L, and the shifted payoff sum per cycle equals W(C_short). Since k^* = i^* + 1 maximizes Phi, we have Phi(i^* + 1) - Phi(j^*) >= 0, so

    W(C_short) = Phi(i^* + 1) - Phi(j^*) - (T - R) >= -(T - R).

Player 2's average payoff using M'(q^*) against M_1(i^*) is therefore

    pi_2(M_1(i^*), M'(q^*)) = v_2 + W(C_short) / L >= v_2 - (T - R) / L.

### Step 6: Conclusion

Because state i^* is visited along the eventual joint cycle of the SPE (M_1, M_2), there is a period t >= 1 along the induced play where M_1 is in state i^* and M_2 is in some state q_2. By Definition 2, player 2 cannot gain by replacing M_2(q_2) (which retains size n and earns v_2) with M'(q^*) (of size n - s):

    v_2 - n * lambda >= v_2 - (T - R) / L - (n - s) * lambda.

Rearranging yields s * lambda <= (T - R) / L, hence

    lambda <= (T - R) / (L * s) <= (T - R) / n.

In the regular regime 2P <= R + S, T > R implies 2P <= R + S < T + S, so T + S > 2P holds automatically (the case T + S <= 2P is vacuous). Proposition 7 gives lambda_alt = (T - R)/2, Proposition 8 gives lambda_3 >= lambda_alt, and the bound above gives lambda <= (T - R)/n <= (T - R)/2 = lambda_alt for every non-defection SPE of size n >= 2. Therefore lambda_3 = lambda_alt.

This completes the proof.

## 5. Computational Verification

All scripts were run under `$RCT_SWARM_TMP/muhammad-rpd/` using exact `fractions.Fraction` arithmetic.

- Proof verifier (`verify_lambda3_theorem.py`): tested 10,000 random regular payoff matrices and cyclic words w with n in {2, 3, 4, 5, 6, 7, 10, 15, 25} and random off-path maps (including S < 0). For every instance, the explicit machine in Step 4 (when w[j^*] = C: 2,003 self-loops and 1,316 longer cycles) or Step 5 (when w[j^*] = D: 6,681 instances) was simulated as an actual Moore machine and matched the exact algebraic identity W = Phi(i^* + 1) - Phi(j^*) - (T - R) with zero failures.
- Exhaustive 3-state search (`search3.py`): checked all 1,296 canonical reachable 3-state Moore machines (2,592 non-canonical) against all 1-state and 2-state deviations on 12 targeted regular matrices (including `(5,3,1,0)`, `(100,99,20,0)`, `(10,9,2,0)`, `(10,8,2,0)`, `(10,9,1,0)`, `(100,90,10,0)`, `(6,5,1,0)`, `(10,7,1,0)`, `(20,19,5,0)`, `(100,99,49,0)`, `(100,99,40,0)`, `(100,98,20,0)`) plus 55 random regular matrices. Found 0 counterexamples to either lambda_3 = lambda_alt or lambda_4 = max{lambda_2, lambda_alt}.
- Cyclic-word SPE search (`search_spe_cyclic.py`, `check_n5.py`, `check_lemma.py`): checked all non-periodic cyclic words of length n = 3, 4, 5, 6 and all C-state off-path completions across multiple payoff matrices (including `(100, 99, 1, 0)` where lambda_alt = 1/2). Every single completion failed either M_C or the (n - 1)-state merger deviation; the worst-case bound achieved across all words of length n was exactly (T - R)/n (attained by C^{n-1}D).
- Targeted lambda_4 NE search (`hunt_lambda4.py`):
  - Exhaustive over all n = 3 cyclic outcome pairs on {(C,C), (C,D), (D,C), (D,D)} and all off-path completions at 7 regular matrices: 0 counterexamples.
  - Exhaustive over all n = 4 cyclic words `CCDD`, `DDCC`, `CCCD`, `DDDC` and all 256 off-path completions under the weaker NE condition (deviations tested only from each single initial state q_0) at 5 regular matrices: 0 counterexamples.
  - Random search of 30,000 symmetric 4-state Moore machines per matrix at 7 regular matrices: 0 counterexamples.

## 6. Next Steps

- Formalize Theorem 1 in Lean 4 (the proof is self-contained, elementary, and requires only finite cyclic arithmetic, one potential function Phi, and explicit construction of the (L - 1)-state Moore machine M').
- For lambda_4 = max{lambda_2, lambda_alt} (NE), the main remaining case is equilibria with introductory states or non-{(C, D), (D, C)} cycles where the merger state i^* is not forced to be visited on a continuation equilibrium.
- Check whether `lambda_3 = lambda_alt` in the paper's proof pipeline should be sent to the verifier/ledger and optionally flagged as a Lean 4 formalization target.
