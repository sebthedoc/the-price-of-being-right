> Priority note (30 December 2026). Answered earlier by others. FrontierEcon (Synth Laboratories), [FE152](https://github.com/synth-laboratories/econ/tree/main/solutions/FE152/v1/), an AI-generated solution dated 21 December 2026 and labelled by them 'Lean checked, human review pending'; we have not checked their Lean file, proves the same bound according to their write-up. They also give a pattern with 298 positions that changes between generations, under which every position has gathered more than two signals per generation after the first. Our answer came later, on 26 December 2026, and our search had missed it. Not counted as solved here.

# Two signals per generation: the answer is no, and the exact bound is 2 - 1/K

Question (Dasaratha and He, arXiv 1911.10116v11, p. 15): "An unresolved question is whether asymmetric observation sets could let all agents aggregate more than two signals per generation."

**Theorem.** Let K ≥ 1 and let Ψ_1, ..., Ψ_K be any subsets of {1, ..., K}. Let r_{t,k} be the number of signals aggregated by the agent in position k of generation t. Then there is a position k with

  liminf_{t→∞} r_{t,k}/t ≤ 2 - 1/K.

The bound is attained: in the complete network (every Ψ_k = {1, ..., K}) every position has r_{t+1,k} - r_{t,k} → 2 - 1/K.

**What it says about the question.** It cannot happen that every position gains more than two signals per generation in the long run, in any of these readings: (i) every liminf r_{t,k}/t > 2; (ii) every increment r_{t+1,k} - r_{t,k} has a limit, or a liminf, above 2; (iii) from some generation on, every increment of every position is above 2. In each case r_{t,k} ≥ 2t - C for all k, so every liminf r_{t,k}/t ≥ 2 > 2 - 1/K. Single generations in which every position gains more than two do exist (in the complete network with K = 3 the first gain is 3), so the statement has to be about the long run. One position alone may do better than 2 - 1/K; the theorem is about the slowest.

## A1. Setting

Generations are t = 0, 1, 2, .... Normalise each private log-signal to mean 1 and variance 1 in state 1. A log-action is then a vector of weights on the private signals (s,j), s ≤ t. Write ⟨·,·⟩ for the ordinary inner product and 1 for the all-ones vector. By the paper's Propositions 1 and 2:

  ℓ_{0,k} = e_{(0,k)},  ℓ_{t+1,k} = e_{(t+1,k)} + P_{t,k},  P_{t,k} = Σ_{j∈Ψ_k} β_j ℓ_{t,j},

where β solves the normal equations Σ_{j'∈Ψ_k} β_{j'} ⟨ℓ_{t,j}, ℓ_{t,j'}⟩ = ⟨1, ℓ_{t,j}⟩ for j ∈ Ψ_k. So P_{t,k} is the orthogonal projection of 1 (on the signals of generations ≤ t) onto the span of the observed ℓ_{t,j}. It exists and is unique also when observed actions are linearly dependent. Put r_{t,k} = ⟨1, ℓ_{t,k}⟩.

If some Ψ_k is empty, then r_{t,k} = 1 for all t and k is the position wanted. If K = 1 and Ψ_1 = {1}, then r_t = t + 1. From here on K ≥ 2 and every Ψ_k is nonempty.

(F1) r_{t,k} = |ℓ_{t,k}|², since ⟨1,P⟩ = |P|² for a projection P of 1, and the own signal adds 1 to both.

(F2) r_{t+1,k} ≥ r_{t,j} + 1 for j ∈ Ψ_k, since |P_{t,k}|² ≥ ⟨1,ℓ_{t,j}⟩²/|ℓ_{t,j}|² = r_{t,j}.

(F3) r_{t,k} ≤ K(t+1), since |P_{t-1,k}|² ≤ |1|² = Kt.

(F4) Σ_{j∈Ψ_k} β_j r_{t,j} = ⟨1, P_{t,k}⟩ = r_{t+1,k} - 1.

## A2. The shift lemma

**Lemma 1.** Let z_0, z_1, ... be real numbers. Define a vector g on the signals by g_{0,k} = z_0 and

  g_{t,k} = z_t r_{t,k} - z_{t-1}(r_{t,k} - 1), t ≥ 1.

Then ⟨g, ℓ_{t,k}⟩ = z_t r_{t,k} for all t and k.

Proof. True for t = 0. If true at t, then by (F4) ⟨g, ℓ_{t+1,k}⟩ = g_{t+1,k} + Σ β_j z_t r_{t,j} = g_{t+1,k} + z_t(r_{t+1,k} - 1) = z_{t+1} r_{t+1,k}. ∎

In words: shift the private signal (t,k) by g_{t,k}. Then every log-action of generation t moves by z_t times its mean. No sign of β is used.

Let A_t be sets of positions with Ψ_i ⊆ A_t for every i ∈ A_{t+1}. For k ∈ A_T the vector ℓ_{T,k} has weight only on signals (t,j) with j ∈ A_t. Cauchy-Schwarz and (F1) give

  z_T² r_{T,k} ≤ Σ_{t≤T} Σ_{j∈A_t} g_{t,j}², k ∈ A_T.  (1)

## A3. Positions that keep up with each other

For a set S of positions let F(S) = ∪_{i∈S} Ψ_i. F preserves unions and nonemptiness. Among the powers of F there are only finitely many maps, so some power G = F^N, N ≥ 1, satisfies G∘G = G. Let S be a nonempty set of least size with G(S) = S (the set G({1,...,K}) is one candidate).

**Lemma 2.** Let q ≥ 0 and i ∈ F^q(S). Then G({i}) = F^q(S).

Proof. G({i}) ⊆ G(F^q(S)) = F^q(G(S)) = F^q(S). Choose m ≥ 1 with Nm ≥ q. The set F^{Nm-q}(G({i})) is nonempty, is fixed by G, and lies in F^{Nm}(S) = S. By minimality it equals S. Apply F^q: F^q(S) = F^{Nm}(G({i})) = G({i}). ∎

Let T be a multiple of N and put A_t = F^{T+N-t}(S) for 0 ≤ t ≤ T+N. Then A_t = F(A_{t+1}) and A_T = S. Let m_t be the least r_{t,j} over j ∈ A_t.

(M1) m_{t+1} ≥ m_t + 1, by (F2).

(M2) r_{t,j} ≤ m_{t+N} for j ∈ A_t and t ≤ T. If i ∈ A_{t+N} = F^{T-t}(S), then G({i}) = F^{T-t}(S) = A_t by Lemma 2 (as F^N(S) = S). So j is reached from i by a chain of exactly N observations, and (F2) gives r_{t+N,i} ≥ r_{t,j} + N.

## A4. The choice of z

Suppose the theorem fails for these Ψ. Then there are a > 2 - 1/K and t_0 with r_{t,k} ≥ a t for all k and all t ≥ t_0 (take a below the least of the finitely many liminfs). We may take a ≤ 2. Put

  γ = 1 - 1/K, θ = 2γ/a.

Since a > 2 - 1/K > 2γ, we have 0 < θ < 1. Fix an integer t_1 ≥ max(t_0, 2). Let z_t = 1 for t ≤ t_1 and

  z_t = z_{t-1}(1 - γ/m_t), t_1 < t ≤ T.

As m_t ≥ a t > 2 here, all factors lie in (0,1). Constants C below depend on K, N, a, t_1 and not on T.

**Lower bound for z.** For s > t_1, (1 - γ/m_s)² ≥ 1 - 2γ/(a s) = 1 - θ/s ≥ (1 - 1/s)^θ, the last step by Bernoulli's inequality with exponent θ in [0,1]. Multiplying,

  z_T² ≥ z_t² (t/T)^θ for t_1 ≤ t ≤ T.  (2)

**Upper bound for z.** Let ε = γ/K, so 0 < ε < 1. By (F3), γ/m_s ≥ ε/(s+1), and 1 - ε/(s+1) ≤ 1/(1 + ε/(s+1)) ≤ ((s+1)/(s+2))^ε, again by Bernoulli. Multiplying from t_1 + 1 to t - 1 and using z ≤ 1,

  z_{t-1}² ≤ z_{t-1} ≤ ((t_1+2)/(t+1))^ε ≤ C m_t^{-ε}, t_1 < t ≤ T.  (3)

The last step is (F3) in the form t + 1 ≥ m_t/K.

## A5. The cost

For t ≤ t_1, g = 1; these signals cost at most K(t_1+1). For t > t_1 and j ∈ A_t,

  g_{t,j} = z_{t-1}(1 - γ r_{t,j}/m_t) = z_{t-1}(1/K - γ(r_{t,j} - m_t)/m_t).

By (M2), 0 ≤ (r_{t,j} - m_t)/m_t ≤ δ_t := (m_{t+N} - m_t)/m_t. So for every κ > 0

  g_{t,j}² ≤ (1+κ) z_{t-1}²/K² + (1+1/κ) z_{t-1}² δ_t².  (4)

*First part.* By (2) with t-1 in place of t, and Σ_{s=1}^{T-1} s^{-θ} ≤ T^{1-θ}/(1-θ),

  Σ_{t_1<t≤T} Σ_{j∈A_t} (1+κ) z_{t-1}²/K² ≤ (1+κ)(1/K) z_T² T/(1-θ).

Here 1 - θ = (a - 2 + 2/K)/a, so this is (1+κ) ρ · a T z_T² with

  ρ = (1/K)/(a - 2 + 2/K) < 1, because a > 2 - 1/K.

*Second part.* Let c = K(N+2)/a. For t ≥ 1, m_{t+N}/m_t ≤ K(t+N+1)/(a t) ≤ c, so δ_t ≤ c and δ_t² ≤ c δ_t. With (3),

  Σ_{t_1<t≤T} z_{t-1}² δ_t² ≤ C Σ_{t_1<t≤T} (m_{t+N} - m_t) m_t^{-1-ε}.

For 0 < x ≤ y ≤ c x the mean value theorem gives x^{-ε} - y^{-ε} ≥ ε(y-x) y^{-1-ε} ≥ ε c^{-1-ε} (y-x) x^{-1-ε}. With x = m_t, y = m_{t+N}, the sum is at most C Σ_{t_1<t≤T} (m_t^{-ε} - m_{t+N}^{-ε}). This telescopes in steps of N and is at most C times the sum of its first N positive terms, each at most 1. So the second part is at most a constant C_κ.

## A6. End of the proof

For k ∈ A_T, r_{T,k} ≥ a T. Put (4) and the two parts in (1):

  a T z_T² ≤ K(t_1+1) + (1+κ) ρ a T z_T² + C_κ.

Choose κ with (1+κ)ρ < 1. Then T z_T² is bounded over all multiples T of N. But (2) with t = t_1 gives T z_T² ≥ t_1^θ T^{1-θ} → ∞. This contradiction proves the bound. ∎

## A7. The bound is attained

In the complete network all positions of a generation share P, so ⟨ℓ_{t,j}, ℓ_{t,j'}⟩ = r_t - 1 for j ≠ j'. The normal equations give β = r_t/(K r_t - (K-1)) and r_{t+1} = 1 + K r_t²/(K r_t - (K-1)). Hence r_{t+1} - r_t = 1 + (K-1) r_t/(K r_t - (K-1)) → 1 + (K-1)/K = 2 - 1/K. This agrees with the paper's Theorem 1 at d = c = K. ∎

## A8. What was known

Dasaratha and He prove the limit for symmetric observation sets (their Theorem 1), always below 2, and report simulations with K = 100 in which no position gained more than two in late generations. The tools here are projection, Cauchy-Schwarz with a chosen shift, Bernoulli's inequality and powers of a map on a finite set, all standard.

## A9. What Lean proves

The process exists for all observation sets (`exists_process`); the theorem (`slowest_position`, `slowest_position_liminf`); reading (iii) above (`not_all_more_than_two`); and the limit for the complete network (`complete_network_attains`). The setting of A1 is taken from Propositions 1 and 2 of the paper.
