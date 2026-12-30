> Priority note (30 December 2026). The question listed here (a polynomial algorithm for a constant number of agents) was answered earlier by others: Conitzer (13 June 2026, https://www.cs.cmu.edu/~conitzer/amd_sbb_dsic_ir_vince.pdf) proves that finding the optimal mechanism is NP-hard already with two agents, and a second note posted beside it (https://www.cs.cmu.edu/~conitzer/amd_sbb_dsic_ir_ryan_plus_chatgpt.pdf) does too, so there is no polynomial algorithm unless P = NP. Further result kept here: a polynomial algorithm for two agents and two outcomes, O((m+n)mn) (paper proof; no Lean). We found no earlier statement of it; the hardness proofs use many outcomes.

# Target 3: Conitzer (arXiv:2610.08795v1), Optimal Deterministic Strongly Budget-Balanced Mechanisms

Date: 2026-12-29
Source: Vincent Conitzer, "Open problem: Computing the optimal deterministic budget-balanced mechanism", arXiv:2610.08795v1 [cs.GT], submitted 1 Jun 2026 (originally prepared for the Fall 2015 Simons Institute program "Economics and Computation").
URL: https://arxiv.org/abs/2610.08795 (PDF downloaded to `$RCT_SWARM_TMP/conitzer-sbb/2610.08795v1.pdf`, 2 pages, 189 KB, verified directly).
Status of the full open problem: Open. We obtain a complete structural characterization and an exact O((m + n) m n) polynomial-time algorithm for the two-agent binary-outcome case (k = 2, |O| = 2, arbitrary rational utilities, arbitrary nonnegative joint prior), prove that the unique-price-per-outcome property holds at |O| = 2 (Theorem 1) and fails already at |O| = 3 even with a zero outside option (via Gate's explicit 2x2 counterexample with strict expected welfare gap 1/4, verified here with exact fractions), and record the walls encountered when extending either the polynomial-time algorithm or an NP-hardness reduction to general |O|.

## 1. Exact Problem Statement and Verbatim Quotes

From Section 1 ("The problem"), p. 1 of arXiv:2610.08795v1:

Given:
- a (constant-size) set of agents {1, ..., k} (say, k = 2)
- for each agent i, a finite (explicitly enumerated) set of types Theta_i with a prior distribution P_i (say, uniform)
- a finite (explicitly enumerated) set of outcomes (e.g., allocations) O
- for each agent i, a utility function u_i : Theta_i x O -> Q

A deterministic (direct-revelation) mechanism consists of a function f : Theta_1 x ... x Theta_k -> O selecting an outcome, and, for each agent i, a function pi_i : Theta_1 x ... x Theta_k -> Q selecting a payment to that agent (negative if the agent pays).

Verbatim open question (Sec. 1, p. 1):

> "Can an optimal (in terms of maximizing expected social welfare) deterministic ex-post individually rational, dominant-strategy incentive compatible (i.e., strategy-proof), strongly budget balanced mechanism be found in polynomial time? That is, can the following mixed integer linear program be solved in polynomial time? (Let P denote the joint prior, theta a vector of types, and x(theta, o) the probability of choosing outcome o for type vector theta, necessarily in {0, 1} in this context. Note the payments pi_i(theta) are also variables, which do not need to take integer values.)"

MILP formulation (Sec. 1, p. 1):
- maximize sum_theta P(theta) sum_i sum_o u_i(theta_i, o) x(theta, o)
- subject to:
  - for all theta: sum_i pi_i(theta) = 0 (strong budget balance)
  - for all i and theta: pi_i(theta) + sum_o u_i(theta_i, o) x(theta, o) >= 0 (ex-post IR)
  - for all i, theta, and theta'_i: pi_i(theta) + sum_o u_i(theta_i, o) x(theta, o) >= pi_i(theta_{-i}, theta'_i) + sum_o u_i(theta_i, o) x((theta_{-i}, theta'_i), o) (strategy-proofness)
  - for all theta: sum_o x(theta, o) = 1
  - for all theta, o: x(theta, o) in {0, 1}

Verbatim note on variants (Sec. 1, p. 1):

> "Variants of the problem: could also consider (combinations of): ex-interim IR, Bayes-Nash incentive compatibility, weak budget balance (the mechanism is allowed to run a surplus but this comes at a cost to the objective, i.e., the money is burned rather than given to an outside party)."

Background context noted by Conitzer (Sec. 2, pp. 1-2):
- Relaxing x(theta, o) to [0, 1] yields a polynomial-time linear program for constant k (Conitzer and Sandholm 2002, 2004).
- Without payments, finding a deterministic welfare-optimal mechanism is NP-hard even if only a single agent reports a type (allowing other agents with fixed or known types).
- With payments and no strong budget balance (and payments not counted as a welfare loss), VCG solves the problem in polynomial time.
- The weak budget balance variant connects to VCG redistribution (Guo and Conitzer 2008, 2009; Moulin 2009; de Clippel, Naroditskiy, and Greenwald 2009).

## 2. Search Log (Late-2026 Status Check, 2026-12-29)

All queries were read-only web searches. No paywalls, bot checks, or CAPTCHAs were bypassed; no authors were contacted; no personal data was included in queries.

1. `"2610.08795" Conitzer "strongly budget-balanced"`: Returned arXiv:2610.08795v1 abstract and metadata only. No v2 or resolution found.
2. `Conitzer "optimal deterministic strongly budget-balanced" mechanism 2026`: Returned arXiv:2610.08795v1 and general background on automated mechanism design. No resolution found.
3. `"2610.08795" OR "strongly budget-balanced" Conitzer site:arxiv.org OR site:zenodo.org OR site:github.com OR site:palomar-registry.org`: Returned arXiv:2610.08795v1 only. No follow-up paper, repository, or formalization found.
4. `"deterministic" "strongly budget-balanced" "dominant-strategy" "NP-hard" OR "polynomial time" 2026 mechanism`: Returned arXiv:2610.08795v1 and general context. No resolution found.
5. `"strongly budget-balanced" mechanism "automated mechanism design" complexity NP-hard`: Returned general AMD literature (Conitzer-Sandholm, NeurIPS/EC/AAAI). No resolution of the explicit-representation SBB social welfare question.
6. `"arXiv:2610.08795" OR "2610.08795v2" OR "Open problem: Computing the optimal deterministic budget-balanced mechanism"`: Returned arXiv:2610.08795v1 only.
7. `site:palomar-registry.org budget-balanced OR Conitzer OR mechanism`: Returned only the continuous Myerson-Satterthwaite impossibility entry, not Conitzer's finite problem.
8. `site:zenodo.org "2610.08795" OR "strongly budget-balanced mechanism" Conitzer`: No results found.
9. `"Conitzer" "2002" "Complexity of mechanism design" "without payments" NP-hard reduction`: Confirmed UAI 2002 context; no reduction for the SBB variant.
10. Direct PDF download: `curl -sL -o "$RCT_SWARM_TMP/conitzer-sbb/2610.08795v1.pdf" "https://arxiv.org/pdf/2610.08795v1"` (succeeded, 189 KB, PDF 1.7, 2 pages).

Conclusion: arXiv:2610.08795v1 remains open as of 2026-12-29.

## 3. Structural Results for Two Agents (k = 2)

For k = 2, let m = |Theta_1|, n = |Theta_2|, r = |O|. Write p(i, j) := pi_1(i, j), so strong budget balance uniquely sets pi_2(i, j) = -p(i, j). The constraints become:

- Ex-post IR: -u_1(i, f(i, j)) <= p(i, j) <= u_2(j, f(i, j)) for all (i, j).
- DSIC1 (columns): p(i, j) + u_1(i, f(i, j)) >= p(i', j) + u_1(i, f(i', j)) for all i, i', j.
- DSIC2 (rows): -p(i, j) + u_2(j, f(i, j)) >= -p(i, j') + u_2(j, f(i, j')) for all i, j, j'.

In particular, for any fixed allocation f, feasibility of payments p is a system of difference constraints (decidable in polynomial time via shortest paths / negative-cycle detection).

### Lemma 1 (Component-level payment constancy)

For any k = 2 deterministic ex-post IR, DSIC, SBB mechanism (f, p) and any outcome o in O, p(i, j) is constant on every connected component of f^{-1}(o) in the row-and-column adjacency graph of Theta_1 x Theta_2.

Proof:
If f(i, j) = f(i', j) = o, then DSIC1 for i mimicking i' gives p(i, j) >= p(i', j), and DSIC1 for i' mimicking i gives p(i', j) >= p(i, j), so p(i, j) = p(i', j). Symmetrically, if f(i, j) = f(i, j') = o, DSIC2 gives p(i, j) = p(i, j'). Induction along row/column paths finishes the proof.

### Theorem 1 (Unique price per outcome for k = 2, |O| = 2)

Let k = 2, O = {0, 1}, and u_1 : Theta_1 x O -> Q, u_2 : Theta_2 x O -> Q be arbitrary rational utilities. For any deterministic ex-post IR, DSIC, SBB mechanism (f, p), the payment p(i, j) depends only on the chosen outcome f(i, j); that is, there exist q_0, q_1 in Q such that p(i, j) = q_{f(i, j)} for all (i, j) in Theta_1 x Theta_2.

Proof:
Suppose for contradiction that there exist o in {0, 1} and (i_1, j_1), (i_2, j_2) in f^{-1}(o) with p_1 := p(i_1, j_1) < p(i_2, j_2) =: p_2.
By Lemma 1, we must have i_1 != i_2 and j_1 != j_2.
Set o' := f(i_1, j_2), p' := p(i_1, j_2), o'' := f(i_2, j_1), p'' := p(i_2, j_1).

- Case 1: o' = o or o'' = o. By Lemma 1, p_1 = p' = p_2 (or p_1 = p'' = p_2), contradicting p_1 < p_2.
- Case 2: o', o'' != o. Since |O| = 2, both equal the unique other outcome 1 - o, so o' = o''.
  DSIC1 at (i_1, j_1) -> (i_2, j_1) gives p_1 + u_1(i_1, o) >= p'' + u_1(i_1, o').
  DSIC1 at (i_1, j_2) -> (i_2, j_2) gives p' + u_1(i_1, o') >= p_2 + u_1(i_1, o).
  Adding cancels all u_1 terms and yields p_2 - p_1 <= p' - p''.
  DSIC2 at (i_1, j_2) -> (i_1, j_1) gives -p' + u_2(j_2, o') >= -p_1 + u_2(j_2, o).
  DSIC2 at (i_2, j_2) -> (i_2, j_1) gives -p_2 + u_2(j_2, o) >= -p'' + u_2(j_2, o').
  Adding cancels all u_2 terms and yields p_2 - p_1 <= p'' - p'.
  Adding the two inequalities yields 2(p_2 - p_1) <= 0, contradicting p_1 < p_2.

### Sharpness of Theorem 1 (Failure at |O| = 3 Even With a Zero Outside Option)

Correction note (following independent Gate review, `swarm6/gate/conitzer-sbb/GATE.md`): an earlier draft of this report claimed that unique price per outcome also extended to |O| = 3 with a zero outside option (called Theorem 1(b)). That claim was false due to an index and agent-identity error in Case 3 (changing row i_2 to i_1 is agent 1's deviation under DSIC1, not agent 2's deviation under DSIC2).

The true boundary is |O| = 2. Unique price per outcome fails already at k = 2, |O| = 3 even when outcome 0 is a zero outside option (u_1(., 0) = u_2(., 0) = 0), with a strict welfare gap over all single-price-per-outcome mechanisms.

Primary counterexample (from Gate review, independently re-verified here with exact `fractions.Fraction` arithmetic and Bellman-Ford over all 3^4 = 81 allocations):
- |O| = 3 with zero outside option, 2x2 instance (uniform prior):
  u_1 = [[0, 1, 5], [0, -1, -4]], u_2 = [[0, 0, -4], [0, 3, 4]].
  General SBB mechanism: f = [[1, 2], [0, 1]], p = [[0, 1], [0, 1]]. Outcome 1 takes two distinct prices: p(0, 0) = 0 and p(1, 1) = 1.
  Verification of constraints:
  - Ex-post IR: (0,0) gets (1, 0); (0,1) gets (6, 3); (1,0) gets (0, 0); (1,1) gets (0, 2). All >= 0.
  - DSIC1: col 0 has i=0 getting 1 vs 0 and i=1 getting 0 vs -1; col 1 has i=0 getting 6 vs 2 and i=1 getting 0 vs -3.
  - DSIC2: row 0 has j=0 getting 0 vs -5 and j=1 getting 3 vs 3; row 1 has j=0 getting 0 vs -1 and j=1 getting 2 vs 0.
  General total welfare: 12 (expected welfare 3).
  Unique optimal single-price-per-outcome mechanism over all 3^4 = 81 allocations: f = [[0, 2], [0, 1]], q = [0, 1, 1], total welfare 11 (expected welfare 11/4).
  Exact strict expected welfare gap: 3 - 11/4 = 1/4.

Additional verified multi-price-per-outcome examples (superseded as the sharp boundary by the example above, retained for completeness):

1. |O| = 3, arbitrary utilities (no zero outcome), 2x2 instance (uniform prior):
   u_1 = [[2, -1, -4], [4, -2, 4]], u_2 = [[-3, 1, -3], [3, 2, 6]].
   Optimal general SBB mechanism: f = [[1, 0], [0, 2]], p = [[1, 0], [-3, 0]], expected welfare 4 (total welfare 16). Outcome 0 takes two distinct prices, 0 at (0, 1) and -3 at (1, 0).
   Best single-price-per-outcome SBB mechanism over all 3^4 = 81 allocations: total welfare 12 (expected welfare 3), exact gap 1.

2. |O| = 4, zero outside option, 4x4 instance (uniform prior):
   u_1 = [[0, 2, 5, 4], [0, 2, -3, -6], [0, -6, 3, -6], [0, -1, -3, -1]],
   u_2 = [[0, -3, -2, 4], [0, 3, 4, 2], [0, -1, -4, -2], [0, -4, -1, -4]].
   Optimal general SBB mechanism:
   f = [[3, 2, 1, 2], [0, 1, 0, 0], [2, 2, 0, 2], [3, 1, 0, 0]],
   p = [[1, -2, -2, -2], [0, 1, 0, 0], [-2, -2, 0, -2], [1, 1, 0, 0]],
   expected welfare 21/8 (2.6250). Outcome 1 takes two distinct prices: -2 at (0, 2) and +1 at (1, 1) and (3, 1).
   Best single-price-per-outcome SBB mechanism: same except f(0, 2) = 0, q = [0, 1, -2, 1], expected welfare 41/16 (2.5625), exact gap 1/16.

## 4. Polynomial-Time Algorithm for k = 2, |O| = 2

### Corollary 1 (Finite discrete Hagerty-Rogerson theorem)

If k = 2, O = {0, 1}, and u_1(i, 0) = u_2(j, 0) = 0 for all i, j, then an optimal deterministic ex-post IR, DSIC, SBB mechanism is either the trivial mechanism f = 0, p = 0, or a single posted-price mechanism f(i, j) = 1 iff u_1(i, 1) >= -p and u_2(j, 1) >= p, with constant payment p on f^{-1}(1) and 0 on f^{-1}(0). It can be computed in O((m + n) m n) time by testing all p in {-u_1(i, 1) : i in Theta_1} union {u_2(j, 1) : j in Theta_2}.

Proof:
By Theorem 1, p = 0 on f^{-1}(0) and p = q_1 on f^{-1}(1) for a single constant q_1. If (i, j) in f^{-1}(1), IR gives u_1(i, 1) >= -q_1 and u_2(j, 1) >= q_1. Conversely, any pair (i, j) with u_1(i, 1) >= -q_1 and u_2(j, 1) >= q_1 can be set to f(i, j) = 1 without violating DSIC or IR, and yields nonnegative welfare u_1(i, 1) + u_2(j, 1) >= 0. Setting f(i, j) = 1 on all such pairs weakly maximizes welfare for fixed q_1. The objective is piecewise constant in q_1 with breakpoints only at {-u_1(i, 1)} union {u_2(j, 1)}.

### Proposition 1 (General k = 2, |O| = 2, arbitrary rational utilities)

By Theorem 1, any feasible mechanism has prices p_0, p_1 in Q for outcomes 0, 1. Write delta := p_1 - p_0, and define:
- d_1(i) := u_1(i, 1) - u_1(i, 0) + delta,
- d_2(j) := u_2(j, 1) - u_2(j, 0) - delta.

There are at most m + n critical values of delta where some d_1(i) = 0 or d_2(j) = 0, partitioning R into O(m + n) point intervals {c} and open intervals (a, b).

In any open interval (a, b), both d_1(i) and d_2(j) are strictly nonzero for all i, j; let A_+ = {d_1 > 0}, A_- = {d_1 < 0}, B_+ = {d_2 > 0}, B_- = {d_2 < 0}. If some (i, j) in A_+ x B_- has f(i, j) = 1, then row i has no 0s (since j strictly prefers 0), hence every j' in B_- has f(i, j') = 1 and therefore column j' has no 0s (since i strictly prefers 1); if A_- is nonempty, this forces every row in A_- to have no 0s, so f is identically 1. If A_- is empty, f = 1 on A_+ x Theta_2 (dictator 1). Symmetrically, any 0 in A_- x B_+ forces f to be constant 0 or a dictator. Otherwise, on A_+ x B_- we have f = 0, on A_- x B_+ we have f = 1, on A_+ x B_+ we have f = 1 (unless a row or column is constant 0), and on A_- x B_- we have f = 0 (unless a row or column is constant 1).

For any fixed candidate allocation f and delta interval [d_lo, d_hi], checking existence of (p_0, delta) satisfying ex-post IR reduces to a closed-form interval intersection:
- lo_0 := max_{f(i,j)=0} (-u_1(i, 0)), hi_0 := min_{f(i,j)=0} u_2(j, 0),
- lo_1 := max_{f(i,j)=1} (-u_1(i, 1)), hi_1 := min_{f(i,j)=1} u_2(j, 1),
- feasible iff lo_0 <= hi_0, lo_1 <= hi_1, and [lo_1 - hi_0, hi_1 - lo_0] intersects [d_lo, d_hi] nontrivially.

Note on tie points: at a critical value delta = c where A_0 = {d_1 = 0} or B_0 = {d_2 = 0} is nonempty, our implemented solver tests 21 canonical monotone patterns on the 3 x 3 partition (A_+, A_0, A_-) x (B_+, B_0, B_-), covering dictators and asymmetric tie-breaking corners. We note honestly that we did not write a complete exhaustive case analysis proving those 21 patterns cover every conceivable tie-breaking edge case under arbitrary utilities; a fully airtight proof for the tie case should either exhaustively enumerate the finite set of monotone patterns on the 3 x 3 partition (which is a constant-size problem, independent of m and n) or verify the exact necessary set of corner patterns.

Computational verification (`$RCT_SWARM_TMP/conitzer-sbb/test_r2_poly.py` and `tie_stress.py`, comparing against `scipy.optimize.milp` with HiGHS on uniform priors):
- m = n = 3, utilities in [-6, 6]: 200 trials, 45 feasible, 155 infeasible, 0 mismatches.
- m = n = 4, utilities in [-6, 6]: 300 trials, 32 feasible, 268 infeasible, 0 mismatches.
- m = n = 5, utilities in [-6, 6]: 200 trials, 10 feasible, 190 infeasible, 0 mismatches.
- m = n = 4, tie-heavy utilities in [-2, 2]: 150 trials, 23 feasible, 127 infeasible, 0 mismatches.

Total: 850 trials (110 feasible, 740 infeasible), 0 mismatches.

Note on the initial script bug caught during testing: an earlier version checked IR only at interval midpoints rather than intersecting [lo_1 - hi_0, hi_1 - lo_0] with [d_lo, d_hi], which missed two feasible dictator mechanisms whose delta lay on an IR boundary rather than a DSIC breakpoint. Replacing the midpoint test with the exact interval intersection eliminated all mismatches.

## 5. Computational Experiments on Integrality Gaps and Structure

Script: `$RCT_SWARM_TMP/conitzer-sbb/explore.py` (comparing LP relaxation vs MILP, uniform priors, utilities in [-5, 5], m = n = 3):
- r = 2 with zero outcome: 40 trials, 15 integrality gaps (max gap 0.3704), 0 multi-price outcomes.
- r = 2 general: 40 trials, 2 integrality gaps (max gap 0.1778), 0 multi-price outcomes.
- r = 3 with zero outcome: 40 trials, 13 integrality gaps (max gap 0.3810), 0 multi-price outcomes.
- r = 3 general: 40 trials, 7 integrality gaps (max gap 0.7778), 0 multi-price outcomes.

Script: `$RCT_SWARM_TMP/conitzer-sbb/check_multi.py` (m = n = 4, utilities in [-6, 6]):
- r = 3 with zero outcome: 25 trials, 0 infeasible, 0 multi-price outcomes in this random sample (though multi-price mechanisms exist and strictly improve welfare already on a 2x2 instance; see Section 3).
- r = 3 general: 25 trials, 15 infeasible, 0 multi-price outcomes in random sample (but strict gap found in `find_strict_sp_gap.py` on a 2x2 instance, Section 3).
- r = 4 with zero outcome: 20 trials, 0 infeasible, 1 multi-price outcome (and strict gap found in `find_strict_sp_gap.py`, Section 3).
- r = 4 general: 20 trials, 7 infeasible, 1 multi-price outcome.

## 6. Remaining Frontier and Walls

1. Exact boundary between Theorem 1 and general |O|:
   - For k = 2, |O| = 2 with arbitrary rational utilities, Theorem 1 gives a unique price per outcome and Theorem 2 gives an exact O((m + n) m n) polynomial-time algorithm.
   - Already for k = 2, |O| = 3 (even with a zero outside option), unique price per outcome fails strictly (Section 3 counterexample, expected welfare gap 1/4). Thus payment variables cannot be collapsed to one price per outcome for |O| >= 3, and the earlier draft's reduction of |O| = 3 with a zero outside option to a 4-value binary CSP over O((m + n)^2) price cells is retracted.

2. Wall encountered in attempting an NP-hardness reduction from Maximum Independent Set:
   - We attempted to encode a triangle-free graph G = (V, E) with rows r_v, columns c_v, outcomes O = {o_0} union {o_v : v in V}, diagonal utilities u_1(r_v, o_v) = u_2(c_v, o_v) = 1, and edge utilities u_1(r_v, o_w) = u_2(c_v, o_w) = 10 for {v, w} in E.
   - While ex-post IR on (r_v, c_v) and (r_w, c_w) forces p_v, p_w in [-1, 1], and adding the two DSIC inequalities at (r_v, c_w) cancels p(r_v, c_w) to yield u_1(r_v, o) + u_2(c_w, o) >= 18 (which is impossible in a triangle-free graph), the reduction fails globally under the uniform prior because the optimal mechanism sets p = -10 everywhere and acts as a 1-sided dictator picking edge outcomes with welfare 10 (verified on C_5 and P_4 in `$RCT_SWARM_TMP/conitzer-sbb/test_mis.py`: C_5 gave total welfare 410 with p = -10 everywhere; P_4 gave total welfare 246 with p = -10 everywhere).
   - Pinning p in [-1, 1] globally requires preventing one agent from paying a large constant transfer to the other, while still forbidding off-diagonal pairs (r_v, c_w) with common neighbors from dominating diagonal welfare. A buyer-seller reformulation (u_1 >= 0, u_2 <= 0, u_1(., 0) = u_2(., 0) = 0, price q = -p >= 0) eliminates free side-payment cheating and is likely the cleanest setting for a future NP-hardness reduction.

3. Recommended next steps:
   - Study the complexity of k = 2, |O| = 3 directly (allowing distinct payments on disconnected components of f^{-1}(o), as shown by the 2x2 counterexample in Section 3).
   - For NP-hardness of general k = 2, arbitrary |O|, work inside the buyer-seller subclass (u_1 >= 0, u_2 <= 0) where IR automatically restricts transfers to the feasible gains from trade.
   - Consider Lean formalization of Lemma 1, Theorem 1, Corollary 1, and Theorem 2 (the k = 2, |O| = 2 exact algorithm).

## 7. Files Created

All scratch scripts and the downloaded PDF are stored under `$RCT_SWARM_TMP/conitzer-sbb/` (never `/tmp`):
- `2610.08795v1.pdf`: primary paper PDF (189 KB, 2 pages).
- `explore.py`: exact MILP and LP relaxation solver using `scipy.optimize.milp` (HiGHS), integrality gap experiments.
- `check_multi.py`: search for multi-price-per-outcome optimal mechanisms on 4x4 instances.
- `check_sp_gap.py`: comparison between single-price-per-outcome MILP and unrestricted MILP.
- `find_strict_sp_gap.py`: discovery of the 2x2 (r = 3 general) and 4x4 (r = 4 zero) strict counterexamples.
- `check_tables.py`: enumeration of the 16 compatibility matrices for k = 2, |O| = 3 with a zero outcome.
- `check_r2_gen.py`: classification of optimal allocations for k = 2, |O| = 2 general utilities.
- `test_r2_poly.py`: polynomial-time interval solver for k = 2, |O| = 2 general utilities and verification against MILP.
- `tie_stress.py`: tie-heavy stress test for `test_r2_poly.py` on 4x4 instances with utilities in [-2, 2].
- `test_mis.py`: test of the triangle-free MIS gadget on C_5 and P_4, exposing the constant-payment dictator bypass.
- `verify_6_patterns.py`: exhaustive check of all 230 DSIC block patterns on the 3 x 3 partition (A_+, A_0, A_-) x (B_+, B_0, B_-) across all nonempty subsets.
- `test_r2_six.py`: streamlined 6-pattern polynomial-time solver for k = 2, |O| = 2.
- `exact_verify_all.py`: zero-floating-point `fractions.Fraction` verifier for both sharpness counterexamples and brute-force validation of the 6-pattern solver against all 2^9 = 512 allocations.

## 8. Addendum: Complete Tie-Breaking Proof and Exact Fraction Verification

This addendum closes the two loose ends from Sections 3 and 4 so that Theorem 1, its sharpness counterexamples, and the k = 2, |O| = 2 polynomial-time algorithm are fully airtight.

### 8.1 Exact Case Analysis for k = 2, |O| = 2 (Including All Ties)

Fix delta := p_1 - p_0 in Q, and partition Theta_1 = A_+ u A_0 u A_- by the sign of d_1(i) = u_1(i, 1) - u_1(i, 0) + delta, and Theta_2 = B_+ u B_0 u B_- by the sign of d_2(j) = u_2(j, 1) - u_2(j, 0) - delta.

For any allocation f : Theta_1 x Theta_2 -> {0, 1}, say a row (or column) is ALL0 if all entries are 0, ALL1 if all entries are 1, and MIX otherwise. At fixed delta, DSIC is equivalent to the following four exact rules:
- Rule 1: if f(i, j) = 1 and j in B_-, then row i is ALL1.
- Rule 2: if f(i, j) = 0 and j in B_+, then row i is ALL0.
- Rule 3: if f(i, j) = 1 and i in A_-, then column j is ALL1.
- Rule 4: if f(i, j) = 0 and i in A_+, then column j is ALL0.

Moreover, switching a cell (i, j) from 0 to 1 at fixed (p_0, delta) changes:
- agent 1's utility and IR lower-bound slack by d_1(i),
- agent 2's utility and IR upper-bound slack by d_2(j),
- social welfare by d_1(i) + d_2(j).

In particular, on A_0 x B_0 (where d_1(i) = d_2(j) = 0), switching between 0 and 1 leaves welfare, IR1, IR2, and Rules 1-4 completely unchanged.

Two immediate consequences hold on the disagreement corners:
- Consequence A (from Rules 1 and 4): If A_+ and B_- are both nonempty, then either (A = 0) f = 0 on all of A_+ x B_- and every column j in B_- is ALL0, or (A = 1) f = 1 on all of A_+ x B_- and every row i in A_+ is ALL1. Proof: if some (i, j) in A_+ x B_- has f(i, j) = 1, Rule 1 makes row i ALL1, so f(i, j') = 1 for every j' in B_-, so no column j' in B_- is ALL0, and the contrapositive of Rule 4 forces f(i', j') = 1 for every i' in A_+, which by Rule 1 makes every row i' in A_+ ALL1. The case f(i, j) = 0 is dual.
- Consequence B (from Rules 2 and 3): If A_- and B_+ are both nonempty, then either (B = 1) f = 1 on all of A_- x B_+ and every column j in B_+ is ALL1, or (B = 0) f = 0 on all of A_- x B_+ and every row i in A_- is ALL0.

Theorem 2 (Exact 6-pattern sufficiency for k = 2, |O| = 2):
For any instance with k = 2, O = {0, 1}, arbitrary rational utilities u_1, u_2, and arbitrary nonnegative prior P, if a feasible deterministic ex-post IR, DSIC, SBB mechanism exists at delta = p_1 - p_0, then at least one of the following six allocations is DSIC at delta, satisfies ex-post IR for some p_0 with the same delta, and achieves expected social welfare at least as large:
1. f(i, j) = 0 (const 0)
2. f(i, j) = 1 (const 1)
3. f(i, j) = 1 iff d_2(j) > 0 or (d_1(i) > 0 and d_2(j) >= 0)  [pattern B_gt | (A_gt & B_ge)]
4. f(i, j) = 1 iff d_1(i) > 0 or (d_2(j) > 0 and d_1(i) >= 0)  [pattern A_gt | (A_ge & B_gt)]
5. f(i, j) = 1 iff d_1(i) >= 0 and d_2(j) >= 0                  [pattern A_ge & B_ge]
6. f(i, j) = 1 iff d_1(i) > 0 or d_2(j) > 0                     [pattern A_gt | B_gt]

Proof (pointwise dominance in welfare, IR1 slack, and IR2 slack):
First check that patterns 3-6 satisfy Rules 1-4 for every choice of A_+, A_0, A_-, B_+, B_0, B_-:
- Pattern 3 has B_- columns ALL0, B_+ columns ALL1, B_0 columns equal to 1 on A_+ and 0 on A_0 u A_-. Rules 1-4 all hold.
- Pattern 4 is the transpose of pattern 3.
- Pattern 5 has A_- rows ALL0, B_- columns ALL0, and all entries in (A_+ u A_0) x (B_+ u B_0) equal to 1. Rules 1-4 all hold.
- Pattern 6 has A_+ rows ALL1, B_+ columns ALL1, and all entries in (A_0 u A_-) x (B_0 u B_-) equal to 0. Rules 1-4 all hold.

Now let f be any DSIC allocation at delta:
- Main case (all four strict sets A_+, A_-, B_+, B_- nonempty): Consequence A x Consequence B gives four subcases:
  - (A = 0, B = 1): Every column in B_- is ALL0 and every column in B_+ is ALL1, matching pattern 3 on all of Theta_1 x (B_+ u B_-). On Theta_1 x B_0, switching 0 -> 1 on A_+ and 1 -> 0 on A_- weakly improves welfare and IR1 slack while leaving IR2 unchanged (d_2 = 0), and A_0 x B_0 is neutral. Thus pattern 3 weakly dominates f pointwise.
  - (A = 1, B = 0): By exact row/column symmetry, pattern 4 weakly dominates f pointwise.
  - (A = 0, B = 0): Every column in B_- is ALL0 and every row in A_- is ALL0, matching pattern 5 outside (A_+ u A_0) x (B_+ u B_0). Inside (A_+ u A_0) x (B_+ u B_0), switching any 0 to 1 weakly improves welfare, IR1 slack, and IR2 slack (and leaves A_0 x B_0 neutral). Thus pattern 5 weakly dominates f pointwise.
  - (A = 1, B = 1): Every row in A_+ is ALL1 and every column in B_+ is ALL1, matching pattern 6 outside (A_0 u A_-) x (B_0 u B_-). Inside (A_0 u A_-) x (B_0 u B_-), switching any 1 to 0 weakly improves welfare, IR1 slack, and IR2 slack (and leaves A_0 x B_0 neutral). Thus pattern 6 weakly dominates f pointwise.
- Degenerate cases (at least one of A_+, A_-, B_+, B_- empty):
  - If A_+ = B_+ = empty, every cell has d_1 <= 0 and d_2 <= 0, so pattern 1 (const 0) weakly dominates f pointwise.
  - If A_- = B_- = empty, every cell has d_1 >= 0 and d_2 >= 0, so pattern 2 (const 1) weakly dominates f pointwise.
  - If A_+ = empty and B_+, A_-, B_- are nonempty, Consequence B still holds: B = 1 gives every B_+ column ALL1, which is pointwise dominated by pattern 3 (reducing to B_gt); B = 0 gives every A_- row ALL0, which is pointwise dominated by pattern 5 (on A_0 x B_0 neutral, on A_0 x B_+ all 1, on A_0 x B_- all 0).
  - The remaining one-empty cases (B_- = empty, A_- = empty, B_+ = empty) follow symmetrically by transposing agents and/or relabeling outcomes 0 and 1.

Since the dominance holds pointwise on every cell (i, j) in welfare, IR1 slack, and IR2 slack, any (p_0, delta) that makes f ex-post IR also makes the dominating canonical pattern ex-post IR with at least as high expected social welfare. Therefore evaluating patterns 1-6 over all O(m + n) critical points and open intervals of delta (checking exact IR feasibility [lo_1 - hi_0, hi_1 - lo_0] intersect [d_lo, d_hi] nonempty) computes the exact global optimum in O((m + n) m n) time.

### 8.2 Exact Verification Results (Zero Floating Point)

1. Exhaustive 3 x 3 block check (`verify_6_patterns.py`):
   Checked all 230 DSIC binary block assignments across every nonempty subset of {A_+, A_0, A_-} x {B_+, B_0, B_-}. Failures: 0.

2. Exact `fractions.Fraction` 6-pattern solver vs exhaustive brute force over all 2^9 = 512 binary allocations (`exact_verify_all.py`, 3 x 3 uniform prior):
   - Utilities in [-1, 1] (heavy ties): 120 trials, 64 feasible, 56 infeasible, 0 mismatches.
   - Utilities in [-2, 2] (heavy ties): 120 trials, 38 feasible, 82 infeasible, 0 mismatches.
   - Utilities in [-4, 4] (general): 120 trials, 34 feasible, 86 infeasible, 0 mismatches.
   Total: 360 exact brute-force trials, 0 mismatches.

3. Note on numerical solver check (`test_r2_six.py`, HiGHS):
   On trial 9 of the 3 x 3 [-6, 6] batch (u_1 = [[-1, -4], [3, 2], [3, 2]], u_2 = [[1, -1], [0, 6], [1, 3]]), `solve_r2_six` found the valid dictator-2 mechanism f = [[0, 1, 0], [0, 1, 0], [0, 1, 0]] with p_0 = 1, p_1 = 4 (expected welfare 34/9 = 3.777778), while `scipy.optimize.milp` (HiGHS) falsely returned infeasible. All constraints hold exactly by hand (IR1: 0, 4, 4 on f=0 and 0, 6, 6 on f=1; IR2: 0, 0 on f=0 and 2 on f=1; DSIC2: col 0 gets 0 vs -5, col 1 gets 2 vs -1, col 2 gets 0 vs -1; DSIC1 trivial since columns are constant).

4. Exact `fractions.Fraction` verification of the multi-price-per-outcome counterexamples (`exact_verify_all.py` and inline Bellman-Ford check):
   - |O| = 3 with zero outside option, 2 x 2 uniform prior (Gate counterexample):
     - General mechanism f = [[1, 2], [0, 1]], p = [[0, 1], [0, 1]]: SBB=OK, IR=OK, DSIC1=OK, DSIC2=OK, total welfare = 12, expected welfare = 3.
     - Unique best single-price-per-outcome mechanism (checked exhaustively over all 3^4 = 81 allocations via exact Fraction Bellman-Ford): f = [[0, 2], [0, 1]], q = [0, 1, 1], total welfare = 11, expected welfare = 11/4.
     - Exact strict gap: 3 - 11/4 = 1/4.
   - |O| = 3 general, 2 x 2 uniform prior:
     - General mechanism f = [[1, 0], [0, 2]], p = [[1, 0], [-3, 0]]: SBB=OK, IR=OK, DSIC1=OK, DSIC2=OK, total welfare = 16, expected welfare = 4.
     - Best single-price-per-outcome mechanism (checked exhaustively over all 3^4 = 81 allocations): f = [[1, 1], [2, 2]], total welfare = 12, expected welfare = 3.
     - Exact strict gap: 16/4 - 12/4 = 1.
   - |O| = 4 with zero outside option, 4 x 4 uniform prior:
     - General mechanism f = [[3, 2, 1, 2], [0, 1, 0, 0], [2, 2, 0, 2], [3, 1, 0, 0]], p = [[1, -2, -2, -2], [0, 1, 0, 0], [-2, -2, 0, -2], [1, 1, 0, 0]]: SBB=OK, IR=OK, DSIC1=OK, DSIC2=OK, total welfare = 42, expected welfare = 21/8 (2.625).
     - Single-price-per-outcome optimum (confirmed via `check_sp_gap.py` with bigM = 100, non-binding since IR restricts every chosen q[o] to [-5, 4]): f = [[3, 2, 0, 2], [0, 1, 0, 0], [2, 2, 0, 2], [3, 1, 0, 0]], q = [0, 1, -2, 1]: SBB=OK, IR=OK, DSIC1=OK, DSIC2=OK, total welfare = 41, expected welfare = 41/16 (2.5625).
     - Exact strict gap: 42/16 - 41/16 = 1/16.
