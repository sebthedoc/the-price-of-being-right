# Problem 236: Must a Pareto optimal split of risk minimise a weighted sum of distortion riskmetrics?

**Source:** Lauzier, Lin and Wang, Mathematical Finance, 10.1111/mafi.70007; authors' copy dated 10 September 2025, p. 13, after Proposition 3; also arXiv:2302.04034.

**Status:** Whole. Edition v53.109.

## Question

Agents share a total risk and each measures their part with a signed Choquet functional with distortion function h_i. If all h_i(1) = 0 and an allocation is Pareto optimal, is there a nonzero choice of weights lambda_i >= 0 for which it minimises the weighted sum of the riskmetrics? The authors write: "we do not know whether this holds true for general distortion functions with h_1(1) = ... = h_n(1) = 0".

## Answer

No, already for two agents. Let (Omega, F, P) be atomless, P(A) = 1/2, X = 1_A. For k = 0..6 let H_1 = (0,0,0,2,1,2,0), H_2 = (0,2,2,1,0,1,0), and for t in [0,1] put h_i(t) = min_k ( H_i[k] + 200 |6t - k| ). Then h_i are Lipschitz (hence of bounded variation), h_i(0) = h_i(1) = 0, and: (1) (X/3, 2X/3) is Pareto optimal in A_2(X) = {(X_1,X_2) in (L^inf)^2 : X_1 + X_2 = X}; its values are (2/3, 2/3). (2) For no lambda in [0,inf)^2 \ {0} does it minimise lambda_1 rho_{h_1}(X_1) + lambda_2 rho_{h_2}(X_2) over A_2(X). We found no published answer (searched 28 December 2026).

## What Lean checks

`Choquet.counterexample` states the values (2/3, 2/3), Pareto optimality over every bounded measurable allocation, and that for every nonzero lambda >= 0 some allocation is strictly cheaper. `Choquet.lower_bound` is the bound on which it rests and `Choquet.space_exists` shows that the assumptions can be met without atoms. No sorry; standard axioms only.

## Not formalised

That the distortions have bounded variation (immediate) and the variant with distortions positive inside (0,1) are not in Lean.

## Limits

h_i are neither monotone nor concave and are contrived (near 0 at the points k/6, of order 100 between them); X is two-valued. Nothing is claimed for continuously distributed X, for monotone, smooth, symmetric or identical distortions, or for n >= 3 agents all taking part. The variant with h_i > 0 on (0,1) (add eta on (0,1), eta < 1/14) is a hand proof, not in Lean, and gives some Pareto optimum, not an explicit one. The typeset journal version was not read. Ghossoub, Ren and Wang (arXiv:2612.25119) study related questions for increasing distortions and constrained allocations; it does not cover this question.

## Files

- [`Choquet.lean`](Choquet.lean): the counterexample in Lean.
- [`RESULT.md`](RESULT.md): the proof in words.
- [`verify.py`](verify.py): randomised numerical check, not part of the proof.

The proof, the Lean file and the checks were made by AI, with a second AI agent independent of the author. No human referee has examined the work. No priority is claimed: we found no published answer (searched 28 December 2026), and the list of works citing the article was not checked. The authors have not been contacted.
