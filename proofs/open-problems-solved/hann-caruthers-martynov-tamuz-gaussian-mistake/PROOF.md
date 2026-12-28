# The probability of a mistake in Gaussian sequential social learning

## The printed question

W. Hann-Caruthers, V. V. Martynov, O. Tamuz, *The speed of sequential asymptotic learning*, arXiv:1707.02689v3 (published in J. Econ. Theory 173 (2018) 383-409; the journal text was not read).

State θ ∈ {+1, -1}, uniform. Signals s_t i.i.d. N(θ, σ²) given θ. Agent t sees a_1..a_{t-1} and s_t and takes the action a_t that matches the more likely state. Section 3.4 defines p_t = P(a_t ≠ θ) and says: "For the Gaussian case, while we cannot estimate p_t precisely, Theorem 5 immediately implies a lower bound: p_t is at least k/t^{1+ε}, for every ε > 0 and k that depends on ε." The conclusion says: "For the Gaussian case we also provide a lower bound for the probability of mistake. Finding a matching upper bound seems beyond our reach at the moment, and provides a compelling open problem for further research."

## Answer

**Theorem.** For every σ > 0 there are C1, C2 > 0 with, for all large t,

    C1 exp(-(2√2/σ) √(log t)) ≤ p_t ≤ C2 exp(-(2√2/σ) √(log t)).

So t^r p_t → ∞ for every r > 0. The paper's lower bound k/t^{1+ε} is true but far from the truth, and no upper bound of polynomial order exists.

## Notation

m = 2/σ². The private log-likelihood ratio L = m s has law N(±m, 2m) given θ = ±1. ℓ is the public log-likelihood ratio of a history h of actions, and the agent plays +1 iff ℓ + L > 0. Put

    a(y) = P+(L > -y),  b(y) = P-(L > -y),  U(y) = y + log(a(y)/b(y)).

Symmetry gives 1-a(y) = b(-y). So after action +1 the new ratio is U(ℓ), and after -1 it is -U(-ℓ). Write x_1 = 0, x_{t+1} = U(x_t): the public ratio when everyone before t played +1. By symmetry p_t = P+(a_t = -1).

**Lemma 1.** U ≥ 0 and U is nondecreasing.
Since dP-_L/dP+_L(l) = e^{-l} ≤ e^{y} on {l > -y}, b(y) ≤ e^y a(y), so U ≥ 0. For monotonicity let g_y be the density of u = L + y under θ = +1, restricted to u > 0. Then e^{U(y)} = ∫g_y / ∫g_y e^{-u}. For y < z the ratio r = g_z/g_y is increasing in u. Let c = ∫g_y e^{-u} / ∫g_y = e^{-u0}. Then (r(u) - r(u0))(e^{-u} - c) ≤ 0, and integrating against g_y gives ∫g_z (e^{-u} - c) ≤ r(u0) ∫g_y (e^{-u} - c) = 0.

Consequently the sign of ℓ is the last action, and after k equal actions from a ratio of the same sign (or zero) we have |ℓ| ≥ x_{k+1}.

**Lemma 2.** Under θ = +1, e^{-ℓ} is a martingale. Hence, from ratio ℓ, P+(ℓ ever ≤ 0 later, or a wrong action at a given later time) ≤ e^{-ℓ}.

Let γ = a(0)(1 - e^{-x_2}) > 0. By Lemma 2, from any ℓ ≥ 0 the probability that all later actions are +1 is at least γ: the first is +1 with probability ≥ a(0), the ratio is then ≥ x_2, and it returns to ≤ 0 with probability ≤ e^{-x_2}.

## Lower bound

For any history, P+(h) = e^{ℓ(h)} P-(h), and by symmetry P-(t times -1) = P+(t times +1). Hence

    p_t ≥ P+(a_1 = ... = a_t = -1) = e^{-x_{t+1}} P+(a_1 = ... = a_t = +1) ≥ γ e^{-x_{t+1}}.

A wrong herd that starts at once is already enough.

## Upper bound

Fix c > 0 and let Z(t) = P+(|ℓ| < c during the first t steps). Then

    p_t ≤ Z(t) + 2 e^{-c}.                                                   (1)

Indeed, if |ℓ| reaches c, look at the first time. If ℓ ≥ c there, a later wrong action has conditional probability ≤ e^{-c} (Lemma 2). The probability that ℓ ever reaches -c is at most e^{-c} (Ville's inequality for e^{-ℓ}, which starts at 1).

Take c = x_{M+1}. From every history, |ℓ| reaches c within 2M steps with probability at least γ. If ℓ ≥ 0, M actions +1 in a row do it. If ℓ < 0, either the next M actions are all -1, which does it, or some action is +1 after j < M steps; then ℓ ≥ 0 and M further actions +1 do it, with conditional probability ≥ γ. Averaging gives at least γ. Hence Z(2MN) ≤ (1-γ)^N, and with (1)

    p_t ≤ (1-γ)^N + 2 e^{-x_{M+1}}    whenever 2MN ≤ t.                       (2)

## Asymptotics of x_t

x_t increases to infinity, and D(y) = U(y) - y = log(a(y)/b(y)) satisfies, by the Gaussian tail bounds, c1 φ(y) ≤ D(y)(y - m) ≤ c2 φ(y) for large y, where φ(y) = exp(-(y-m)²/4m) and c1, c2 > 0. So V(y) = 1/φ(y) increases along the sequence by amounts V(x_{t+1}) - V(x_t) bounded above and below by positive constants. Hence V(x_t) is of order t, (x_t - m)² = 4m log t + O(1), and

    x_t = 2√(m log t) + m + o(1) = (2√2/σ) √(log t) + 2/σ² + o(1).

## Conclusion

In (2) take N = ⌈x_{t+1}/γ⌉ and M = ⌊t/(2(N+1))⌋. Then (1-γ)^N ≤ e^{-x_{t+1}}. Since N = O(√(log t)), log(t/M) = O(log log t), so √(log t) - √(log M) → 0 and x_{M+1} = x_{t+1} + o(1). So p_t ≤ (3 + o(1)) e^{-x_{t+1}}. Together with the lower bound,

    γ ≤ liminf p_t e^{x_{t+1}} ≤ limsup p_t e^{x_{t+1}} ≤ 3,

and the theorem follows from the formula for x_t. ∎

## Lean

`Main.lean` (Lean 4.36.0, Mathlib) proves the whole chain, starting from i.i.d. Gaussian signals on the product space. `axioms.txt`: only propext, Classical.choice, Quot.sound.

| statement | Lean name |
|---|---|
| ℓ is the Bayesian log-likelihood ratio of the observed actions | `pub_is_bayes` |
| p_t of the model equals the recursion used in the proofs | `mistake_eq` |
| lower bound; (2) | `lower`, `upper` |
| x_t - 2√(m log t) → m | `x_asymp` |
| the theorem | `mistake_order` |
| t^r p_t → ∞ | `no_polynomial_bound` |

In Lean `x m n` is x_{n+1} and `mistake σ t` is p_t (average over both states).

## Scope

Uniform prior and the paper's signal model (means ±1, common variance σ²). Unequal priors, other signal laws and the paper's time-to-learn questions are not treated. The constants C1, C2 are not optimised, and whether p_t exp((2√2/σ)√(log t)) converges is not settled here.
