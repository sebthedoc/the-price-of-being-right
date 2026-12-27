# The 4/3 conjecture (Jackson–Malladi–McAdams, arXiv:2608.18283, footnote 19): proven

## Statement and status (27 December 2026)
- Appendix B, Prop. 2 of arXiv:2608.18283v1: one chain, p1 ≥ p0, symmetric noise μ ≤ 1/2. It proves 4/3 at t=1 and 3/2 for t>1.
  Footnote 19, on the 3/2: "We conjecture that the bound is 4/3 for any t>1."
- The same proposition and conjecture are in the authors' earlier paper "Learning through the Grapevine", arXiv:1812.03354, as Proposition 4 and a footnote (chain length written T). Both versions state it open. We are not aware of an earlier proof; the search was limited.
- "Limited learners" = survival rule S, content rule C (coin flip if nothing arrives and θ=1/2), naive rule N (follow the prior).

## Proven (Lean, `LearnerRatio.lean`; no sorry; axioms propext, Classical.choice, Quot.sound)
- `four_thirds`: U_B ≤ 4/3 · max(U_S, U_C, U_N) for every t, all θ, 0 ≤ p0 ≤ p1 ≤ 1, and also **asymmetric**
  noise μ01, μ10 ≥ 0 with μ01+μ10 ≤ 1 (more general than Prop. 2).
- `sharp`: for every t ≥ 1, p1=1, p0^t=1/2, μ=0, θ>1/2 gives ratio exactly 2/(1+θ) → 4/3. So 4/3 is the best constant.
- `naive_needed`: without N the bound is false (θ=9/10, p0=p1=7/10, μ=1/2, t=1).

## The proof in words
Let A, B, E be the joint weights of (state, observation 1 / 0 / nothing). The Bayesian differs from all of S, C, N only when
it guesses 1 after "1", and 0 after "0" and after nothing, with θ ≥ 1/2. (Uses: state 1 survives at least as often,
and Pr(1|1)Pr(0|0) ≥ Pr(0|1)Pr(1|0), because each relay step has a nonnegative determinant.) Then for θ > 1/2

  U_B − (U_B − U_S) − (U_B − U_C) = θ.

So the smaller gap is at most (U_B − θ)/2, and U_B / max(U_S,U_C) ≤ 2U_B/(U_B+θ) ≤ 2/(1+θ) < 4/3, since U_B ≤ 1.
At θ = 1/2 the coin flip halves the C gap and the ratio is at most 6/5. Hence 4/3 is a supremum, not attained (non-attainment is checked by hand only, not in Lean).

## Computed (`check.py`, exact fractions)
- 133,751 instances (grid in twelfths, plus random asymmetric ones, t ≤ 8): no violation; largest ratio found 24/19.
- Near-extremal points for t=1..10 give 1.33333.
- Without N the largest ratio found is about 6.04.

## Remarks and open
- The paper calls N dominated in the relevant case. That holds in the case where the Bayesian beats everyone, but N is
  not dominated in general, so it must stay in the maximum.
- Not covered here: several chains (the footnote does not concern them; the paper says tight bounds there are difficult).

## Recheck
Run `lake env lean LearnerRatio.lean` in a project with Mathlib (Lean 4.36.0), and `python3 check.py`.
