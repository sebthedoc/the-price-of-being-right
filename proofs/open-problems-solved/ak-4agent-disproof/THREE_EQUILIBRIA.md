# At least three equilibria with equal risk tolerances

Status: Lean checks the statement with the degree theorem as a hypothesis, which is not formalised ([`AKThreeEquilibria.lean`](AKThreeEquilibria.lean), theorem `three_equilibria_equal_tolerances`; companion release v1.4.0, doi:10.5281/zenodo.25693270). Sard's theorem and the implicit function theorem are taken from Mathlib. The text below is the argument in words; the Lean proof need not follow it step by step. It was read by an AI session that did not write it. No human referee has examined it.

## Statement

Let there be n agents with equal risk tolerances 1/n and m states, where n >= 7 and m >= 4, or n >= 5 and m >= 5. Then the set of beliefs with at least three equilibria contains a non-empty open set.

The statement does not say that the beliefs for which Lean checks a negative determinant have three equilibria. It says nothing about how many beliefs outside that open set do.

## What it rests on

- A witness checked by Lean: an equilibrium with det J_r < 0 ([`AKEqualAll.lean`](AKEqualAll.lean)).
- J is the derivative of the map F below (proved on paper in the companion manuscript, which is not part of the companion releases and is not yet public). Lean does not need this identification from the manuscript as a separate assumption.
- The degree theorem of that manuscript: if all equilibria of a game are regular, the signs of det J_r over them add up to +1. It uses classical degree theory, cited and not formalised.
- Sard's theorem.
- That the equations below describe Nash equilibrium: a theorem of Anthropelos and Kardaras (2017), cited and not formalised.

## Setting

Risk tolerances delta_i > 0 with sum 1 are fixed; write delta_-i = 1 - delta_i. A choice of beliefs is a pair (C*, Q*): Q* a probability on the m states with all weights positive, and C* an allocation with sum_i C*_i = 0 in every state and E_Q* C*_i = 0. For an allocation C with C_i > -delta_-i and sum_i C_i = 0 put M(C) = sum_j delta_j log(1 + C_j / delta_-j), state by state. An equilibrium of (C*, Q*) is (z, C, q) with sum_i z_i = 0 and

1. C_i + delta_i log(1 + C_i / delta_-i) = z_i + C*_i + delta_i M(C),
2. q proportional to Q* exp(-M(C)),
3. E_q C_i = 0.

For each z and each beliefs, equation 1 has exactly one solution C(z) in each state, and q then follows from 2. Put F(z, C*, Q*) = E_q C(z). Its values have sum zero, and its zeros are the equilibria. J_r is the matrix of the derivative of F in z on {sum z = 0}.

## Proof

1. Let B be the set of beliefs, and let E be the set of pairs (C, q) with q a probability with positive weights, C_i > -delta_-i, sum_i C_i = 0 and E_q C_i = 0. Both are smooth manifolds of dimension n(m-1).

2. Define Psi : E -> B. Given (C, q), let Q* be proportional to q exp(M(C)), let H_i = C_i + delta_i log(1 + C_i / delta_-i) - delta_i M(C), let z_i = E_Q* H_i and C*_i = H_i - z_i. Because the delta_i add up to 1, sum_i H_i = 0, so sum_i z_i = 0 and sum_i C*_i = 0. Psi is smooth, and the equilibria of beliefs theta are in one-to-one correspondence with the points of Psi^{-1}(theta).

3. F is a submersion at each of its zeros. Let (C, q) belong to a zero. For a small vector y with sum zero, replace C_i by C_i + y_i in every state, keep q, and define Q*, z and C* by the formulas of step 2. These beliefs and this z satisfy equations 1 and 2 with the allocation C + y, so F at them equals y. This is a smooth right inverse of F through the zero.

4. Hence the zero set of F is a manifold, parametrised by E through (C, q) -> (z, Psi(C, q)), and Psi is the projection of the zero set to the beliefs. At a point of the zero set the projection has a surjective derivative exactly when the range of the derivative of F in the beliefs lies in the range of its derivative in z. By step 3 the two ranges together give everything, so the derivative in z is then invertible. Consequently, at a regular value of Psi every equilibrium has det J_r != 0.

5. Psi is infinitely differentiable and maps between manifolds of equal dimension. By Sard's theorem its critical values have measure zero.

6. Take a witness with det J_r < 0. By the implicit function theorem, with delta fixed, a negative equilibrium persists for all beliefs in a non-empty open set U. By step 5, U contains a regular value theta_1. The equilibria of theta_1 are finitely many and regular, and the signs of det J_r over them add up to +1. One sign is -1, so at least two are +1. So theta_1 has at least three equilibria.

7. The three equilibria of theta_1 are regular, so by the implicit function theorem they persist for all beliefs near theta_1. Hence the set of beliefs with at least three equilibria contains a non-empty open set.
