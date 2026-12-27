# Do Pareto optima of signed-Choquet risk sharing always have Negishi weights?

**Answer: no.** There is a counterexample with two agents, a total risk taking only the values 0 and 1, and
continuous piecewise-linear distortions with h(0)=h(1)=0. It is proved by hand below and checked in Lean.

## The question

Lauzier, Lin, Wang, "Risk sharing, measuring variability, and distortion riskmetrics", arXiv 2302.04034v2, after
Proposition 3: does Pareto optimality of (X_1,...,X_n) in A_n(X) imply that it minimises sum λ_i ρ_{h_i} over all
allocations for some λ ∈ [0,∞)^n \ {0}? "We do not know whether this holds true for general distortion functions
with h_1(1) = ··· = h_n(1) = 0."

Status, searched 28 December 2026: the same sentence is in the authors' copy dated 10 September 2025. We found no published answer. The typeset journal version and the list of works citing the article were not checked. Related work: Ghossoub, Ren and Wang, "Pareto Optimality for Distortion Risk Measures Beyond Risk Aversion", arXiv:2612.25119, considers increasing distortions and constrained allocations; it does not cover this question. No priority is claimed.

## The counterexample

Probability space atomless, P(A) = 1/2, **X = 1_A**. Two agents, ρ_h(W) = ∫_{-∞}^{∞} h(P(W>x)) dx (since h(1)=0).

h_i(t) = min over k=0..6 of ( H_i[k] + 200·|6t − k| ), with

| k (t = k/6) | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| H_1 | 0 | 0 | 0 | 2 | 1 | 2 | 0 |
| H_2 | 0 | 2 | 2 | 1 | 0 | 1 | 0 |

Both are Lipschitz (so of bounded variation), with h(0)=h(1)=0, neither monotone nor concave.

**Theorem.**
1. The proportional allocation Z = (X/3, 2X/3) has values (2/3, 2/3) and is Pareto optimal in A_2(X).
2. Z is not λ-optimal for any λ ∈ [0,∞)² \ {0}.

With E independent of A and P(E) = 1/3:

| allocation (X_1, X_2) | (ρ_1, ρ_2) |
|---|---|
| Z = (X/3, 2X/3) | (2/3, 2/3) |
| P = (0, X) | (0, 1) |
| Q = (X + 1_E, −1_E) | (1, 0) |

**Part 2 follows from the table.** The average of P and Q is (1/2, 1/2), below (2/3, 2/3) in both coordinates.
So for every λ ≠ 0, min(λ·ρ(P), λ·ρ(Q)) ≤ (λ_1+λ_2)/2 < λ·ρ(Z).

**Part 1 follows from this bound, valid for every allocation:** ρ_1+2ρ_2 ≥ 2 or 2ρ_1+ρ_2 ≥ 2,
that is, ρ_2 ≥ min(1 − ρ_1/2, 2 − 2ρ_1). If ρ_1 ≤ 2/3 and ρ_2 ≤ 2/3, both alternatives force equality.

The frontier has a concave kink at Z: two families of allocations cross there and cannot be mixed.

## Proof of the bound

Take any bounded Y = X_1. Put α(y) = P(A, Y≥y) and β(y) = P(A^c, Y≥y).

**Layers.** For u ∈ (0,1] define the sequence z_{2k} = 6α(u+k), z_{2k+1} = 6β(u+k), k ∈ Z.
Then z_{n+2} ≤ z_n, z = 3 far to the left and z = 0 far to the right. Let w_n = z_n + z_{n+1},
H(w) = h_1(w/6) and G(w) = h_2(1 − w/6). At the integers 0..6, H = (0,0,0,2,1,2,0) and G = (0,1,0,1,2,2,0).
Cutting each integral into unit intervals gives ρ_1 = ∫_0^1 V_1(u) du and ρ_2 = ∫_0^1 V_2(u) du, where
V_1 = Σ_{n even} H(w_n) and V_2 = Σ_{n odd} G(w_n).

**Chain property.** For u ≤ v and all n: z_n(v) ≤ z_n(u) ≤ z_{n−2}(v).

**Step 1 (rounding).** Suppose V_1<2 and V_2<2. Then every w_n is within 1/100 of an integer g_n ∈ {0..6}, and g
is nonincreasing. Let c_n = g_n − g_{n+1} + g_{n+2} − … (a finite sum), so c_n + c_{n+1} = g_n. The error
r_n = z_n − c_n satisfies r_n = (w_n − g_n) − r_{n+1}. Induction from the right gives
−0.02 g_n ≤ r_n ≤ (w_n − g_n) + 0.02 g_n, hence |r_n| ≤ 0.13.
So c is an integer layer with c_{n+2} ≤ c_n, c ∈ {0..3}, and Σ H(g_even) ≤ V_1, Σ G(g_odd) ≤ V_2.
Since |r_n| < 1/4, every inequality z ≤ z' between two such layers passes to c ≤ c'.

**Step 2 (shapes of cheap layers).** Let p be the last index with c_n = 3 for all n ≤ p. Then g_p = 3 + c_{p+1} ∈ {3,4,5}.

- Type Q, V_1+2V_2<2: G = 0 at all odd n, H ≤ 1 at all even n. Then p is even, g_p = 4, c_{p+1} = 1. Next
  g_{p+1} = 1 + c_{p+2} ≤ 4 sits at an odd index, so it equals 2. Hence **c_{p+1} = c_{p+2} = 1**.
- Type P, 2V_1+V_2<2: H = 0 at all even n, G ≤ 1 at all odd n. Call the last index r. Then r is odd, g_r = 3,
  **c_{r+1} = 0**, and therefore c_n = 0 at all even n > r.

**Step 3 (the two types cannot share an allocation).** Let c be a type Q layer and c' a type P layer.
- If c_n ≤ c'_n ≤ c_{n−2}: c'_{p+2} ≥ c_{p+2} = 1 and p+2 is even, so p+3 ≤ r. Then 3 = c'_{p+3} ≤ c_{p+1} = 1.
  Contradiction.
- If c'_n ≤ c_n ≤ c'_{n−2}: c'_p ≥ c_{p+2} = 1 and p is even, so p+1 ≤ r. Then 3 = c'_{p+1} ≤ c_{p+1} = 1.
  Contradiction.

**Conclusion.** Either every layer has V_1+2V_2 ≥ 2, or some layer is of type Q and then no layer is of type P,
so every layer has 2V_1+V_2 ≥ 2. Integrate over u. ∎

## Variant: distortions strictly positive on (0,1)  (hand proof only, not in Lean)

h_i above vanishes at some interior points. That is not essential. Take h_i' = h_i + η·1_{(0,1)} with
0 < η < 1/14 (adds η times the essential range; discontinuous at the ends, still in HBV).
- Among allocations no worse than Z, minimise ρ_1'+ρ_2'. Ranges are bounded by 2/3 divided by η, up to constants.
  Both h_i' are lower semicontinuous, so a weak limit of a minimising sequence attains the minimum. It is a Pareto
  optimum Z'.
- The bound above still holds, because ρ' ≥ ρ. So ρ_1'(Z') ≥ 2/3 − 4η/3 and ρ_2'(Z') ≥ 2/3 − 2η/3.
- The average of P and Q is now (1/2+η, 1/2+η), still strictly below. So Z' is not λ-optimal for any λ.

## What was verified, and how

**Lean** ([`Choquet.lean`](Choquet.lean), Lean 4 / Mathlib v4.36.0). Compiles with exit code 0 and no `sorry`; the axioms of
the main theorem are `propext`, `Classical.choice`, `Quot.sound`.
- `Choquet.counterexample`: for any probability space with such A and E: Z has values (2/3,2/3), is Pareto optimal
  among all bounded measurable allocations, and for every nonzero λ ≥ 0 some allocation is strictly cheaper.
- `Choquet.lower_bound`: the bound for every allocation. `Choquet.space_exists`: the assumptions are satisfiable
  (Lebesgue on (0,1], no points of positive mass).
- ρ is defined as formula (2) of the paper, and integrability is proved, not assumed.
- Not formalised: that h_1, h_2 have bounded variation (immediate: minimum of seven Lipschitz functions), and the
  strictly positive variant.
- Run: `lake env lean Choquet.lean` in a project with Mathlib.

**Numerics** ([`verify.py`](verify.py), independent of the proof): 11 133 randomised descent runs on 24 atoms, computing ρ
from the definition. The bound was never violated (smallest slack 0.0). P, Q, Z give the values in the table.

**Why this is not a loophole**
- Pareto optimality is over all allocations, not only comonotonic ones.
- Weights with a zero component are excluded too.
- X is not constant, and both agents have a strictly positive value at Z.
- Q is not comonotonic. Within comonotonic allocations Z does have weights (λ = (1,2)), as Proposition 7 of the
  paper requires.
- h_1, h_2 are not concave, as the paper's positive result for concave distortions requires.

## Computed only (not proofs)

- The example came from an exact finite model of X = 1_A and a random search over node values. The model's frontier
  is min(1 − x/2, 2 − 2x) on [0,1], and was the same on finer grids.
- No counterexample turned up in the searches on 4 probability atoms. This does not show none exists there.

## Open

- A counterexample, or a proof, for continuously distributed X.
- n ≥ 3 agents who all have positive value at the Pareto point (the question for n = 2 is what is settled here).
- Smooth, symmetric, or identical distortions.
- Which conditions on non-concave h still give weights.
