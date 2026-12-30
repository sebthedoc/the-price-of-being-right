# The degree-n separation conjecture for weak n-convex orders is false for every n >= 4

Source: C. Su, Y. Guan, Z. Zou and T. Hu, "Explicit Separation Theorems for Weak 3-Convex and Increasing Convex Orders", arXiv:2610.37025v2 (10 December 2026), Section 5.

## The question

Conjecture 5.1, verbatim:

> "Let n≥4, and let X,Y∈L^{n-1} be such that min{essinf X, essinf Y}=−∞. Then X≤_{n-wcx} Y if and only if there exists a random variable Z∈L^{n-1} such that X≤_{(n−1)-cx} Z≤_{n-cx} Y."

Write π^m_X(x) = E(X − x)_+^m. X ≤_{n-wcx} Y means E X^k = E Y^k for k ≤ n − 2 and π^{n−1}_X ≤ π^{n−1}_Y. X ≤_{n-cx} Y means in addition E X^{n−1} = E Y^{n−1}.

## Answer

No. The "only if" direction fails for every n ≥ 4: there are X, Y in L^{n−1}, with Y unbounded below and X ≤_{n-wcx} Y, for which no Z in L^{n−1} satisfies X ≤_{(n−1)-cx} Z ≤_{n-cx} Y. Conjecture 5.2 of the same paper fails with it at m = n − 2. The case n = 4 is checked in Lean; general n is a written proof.

## An explicit example at n = 4

X: P(−1) = 1/8, P(0) = 1423/2048, P(2) = 369/2048.

Y: P(−1/2) = 125/256, P(0) = 227/2048, P(1) = 369/1024, P(3) = 41/1024, and P(−k) = 2^{−k}/2048 for k = 1, 2, ...

Y is unbounded below, X ≤_{4-wcx} Y, and no Z exists.

## Proof for every n ≥ 4

### Construction

Put a = 1/2 (n even) or a = 2 (n odd), and w = a^{−(n−2)}. Let τ be an unbounded law on [1, ∞) (n even) or on [2, ∞) (n odd) with all moments, and m_j = ∫ t^j dτ. Let ν = w_ε δ_a + ε τ, where w_ε a^{n−2} + ε m_{n−2} = 1 and ε > 0 is small, and D_k = ∫ t^k dν − 1. Then D_{n−2} = 0.

On the negative side, X has mass p at −1 and Y has mass p ν(dt) at −t. On the positive side take a bounded signed density Δ on a bounded interval of (0, ∞) with

∫ s^k Δ = −(−1)^k D_k for 1 ≤ k ≤ n − 2, ∫ s^{n−1} Δ = 0,

and H(x) = ∫ (s − x)_+^{n−1} Δ(ds) ≥ 0 for x ≥ 0.

Such a Δ exists. The conditions fix the derivatives of H at 0 up to order n − 2: H(0) = H'(0) = 0 and H''(0) = (n−1)(n−2)(−1)^{n−2} D_{n−3} > 0 for small ε (at ε = 0 it equals (n−1)(n−2) for n even and half that for n odd). Take for H the Taylor polynomial of degree n − 2 with these derivatives times a smooth cutoff that equals 1 near 0 and has small support. This H is nonnegative, and Δ = (−1)^n H^{(n)}/(n−1)!.

Now let X = p δ_{−1} + p |Δ| + α δ_0 and Y = p ν(reflected) + p (|Δ| + Δ) + β δ_0, where α and β complete the total mass to 1 and p is small.

### X ≤_{n-wcx} Y

For 1 ≤ k ≤ n − 2, E Y^k − E X^k = p [(−1)^k D_k + ∫ s^k Δ] = 0, and E Y^{n−1} − E X^{n−1} = c p with c = (−1)^{n−1} D_{n−1}. Here c is 1/2 + O(ε) for even n and 1 + O(ε) for odd n, so c > 0.

Let h = (π^{n−1}_Y − π^{n−1}_X)/p. For x ≥ 0, h(x) = H(x) ≥ 0. For x = −u < 0,

h(−u) = c + (−1)^n [∫ (t − u)_+^{n−1} dν − (1 − u)_+^{n−1}],

with h(0) = 0 and ∂_u h(0) = 0. At ε = 0, ∂_u h equals (n−1)[(1−u)_+^{n−2} − (1−2u)_+^{n−2}] for even n and (n−1)[(1−u/2)_+^{n−2} − (1−u)_+^{n−2}] for odd n. Both are nonnegative, strictly positive on (0, 1), and ∂²_u h(0) > 0.

For small ε > 0: near 0 the convexity persists; away from 0, h falls by at most O(ε), uniformly in u (for even n the τ term has a favourable sign, and for odd n it is at most ε m_{n−1}), while the function at ε = 0 is bounded below by a positive constant. So h ≥ 0.

### No Z exists

Suppose X ≤_{(n−1)-cx} Z ≤_{n-cx} Y and put G = π^{n−1}_Z − π^{n−1}_X. Then G' = −(n−1)(π^{n−2}_Z − π^{n−2}_X) ≤ 0 and G → 0 at +∞, so G ≥ 0. Also G ≤ π^{n−1}_Y − π^{n−1}_X, which vanishes at 0. Hence G = 0 on [0, ∞): Z and X have the same law on (0, ∞), and E Z_+^k = E X_+^k for k ≤ n − 1.

With W = max(−Z, 0), the moment equalities give E W^k = p for 1 ≤ k ≤ n − 2 and E W^{n−1} = p + (−1)^{n−1} c p.

- n even: E W^{n−1} = p(1 − c). The Cauchy–Schwarz inequality gives p² = (E W^{n−2})² ≤ E W^{n−3} · E W^{n−1} = p²(1 − c). This is impossible.
- n odd (n ≥ 5): E W(W − 1)² = p − 2p + p = 0, so W takes only the values 0 and 1. Then E W^{n−1} = p, not p(1 + c). This is impossible.

For n = 3 neither step is available, which agrees with the theorem the paper proves there.

## A bounded example at n = 4

X = {−1: 3/22, 0: 29/44, 2: 9/44}, Y = {−1/2: 6/11, 1: 9/22, 3: 1/22}. Here E X = E Y = 3/11, E X² = E Y² = 21/22, E Y³ − E X³ = 3/44, and π³_Y − π³_X ≥ 0 with equality at x = 0. No Z exists.

## What is checked

- `SepOrder.lean` (Lean 4 with Mathlib) covers n = 4: the bounded example, the unbounded example and the absence of Z. It uses no `sorry`, `admit`, `native_decide` or new axiom. The orders are stated through the moments and the functions π^m above.
- n ≥ 5 is a written proof. An independent AI reader checked it line by line and rechecked the construction for n = 4 to 14 in exact arithmetic.
- `check_exact_n4_to_n8.py` (needs numpy and scipy) builds finite bounded examples for n = 4 to 8 with exact moments; it tests the positivity of h on a grid only, which is not a proof.
- The work and the checks were done by AI; no human referee has examined them.
