# Policy-wise stability and the long-run discount condition, for Borel state spaces

Paper proof written by one AI session; one step was replaced and two gaps were filled by a second AI session, and those
three changes were checked by a third. Not machine-checked. No human referee.

## Question and setting

Peng, Stachurski and Yeh, arXiv:2612.38181v1, Appendix B: "Whether stability of each policy operator suffices under the
conditions of Theorem 4.1 (a) is an open question, discussed in Section 7."

Setting of Theorem 4.1(a): X, A separable metric; Γ from X to A nonempty, compact-valued, continuous, with graph G; K a
kernel from G to X with L = sup K(x,a,X) < ∞ (discount factors may exceed 1), weak Feller. Σ is the set of Borel
selectors of Γ; K_σ h(x) = ∫ h dK(x,σ(x),·); D g(x) = sup_{a∈Γ(x)} ∫ g dK(x,a,·); ρ(·) = lim ‖·ⁿ1‖^{1/n}. The long-run
discount condition is ρ(D) < 1. Stability of the policy operator of σ means ρ(K_σ) < 1.

**Added hypothesis, not in the paper: X is a Borel subset of a Polish space.**

## What was known before

Finite X and A (Proposition 5.1 of the paper). A uniform version for substochastic kernels (Pliska 1978, as reported
by James and Collins; Pliska's chapter was not read). Countable state spaces with discount factors at most one
(James and Collins, J. Appl. Prob. 43 (2006) 603–621, Theorem 3 and the remark after it). Related results under
stronger compactness assumptions in nonlinear Perron–Frobenius theory (Akian, Gaubert and Nussbaum,
arXiv:1112.5968) and risk-sensitive control.

## Theorem

Assume the setting above and that X is a Borel subset of a Polish space. Then some σ ∈ Σ has ρ(K_σ) = ρ(D).

**Corollary.** ρ(K_σ) < 1 for every σ ∈ Σ ⇔ ρ(D) < 1. So under 4.1(a) policy-wise stability already gives all the
conclusions of that theorem. No condition on r is used.

## Proof

Put r := ρ(D). Since K_σ ≤ D, ρ(K_σ) ≤ r, so only "≥" for one σ is needed. Take r > 0.

### 0. The key step

**(S)** If h ≥ 0 is bounded Borel, h ≠ 0, and K_σ h ≥ s h, then ρ(K_σ) ≥ s. Indeed K_σⁿ h ≥ sⁿ h, so
‖K_σⁿ1‖·sup h ≥ sⁿ·sup h.

**(M) Measurable maximisers.** Let h ≥ 0 be bounded usc on X (or on a compact C, with the integral taken over C).
Then f(x,a) = ∫ h dK(x,a,·) is bounded usc on G by weak Feller and the Portmanteau theorem, v(x) = max_{a∈Γ(x)} f(x,a)
is usc (Berge), and there is a Borel selector of Γ attaining it. Proof: let Â be the completion of A. Γ is upper
hemicontinuous with compact values, so G is closed in X × Â. The set {(x,a) ∈ G : f(x,a) ≥ v(x)} is Borel and has
nonempty compact sections, so it has a Borel uniformisation by the Arsenin–Kunugui theorem (Kechris, *Classical
Descriptive Set Theory*, Theorem 18.18). X is used as a Borel subset of a Polish space. ∎

For compact C ⊂ X let D_C g(x) = max_{a∈Γ(x)} ∫_C g dK(x,a,·), x ∈ C. By (M), D_C maps bounded usc g ≥ 0 on C to usc
functions, and the maximum is attained by a Borel selector.

If s > 0 and λ s' < 1, where s' = ρ(D_C), then u = 1 + λ D_C u has a unique bounded solution u ≥ 1, which is usc
(some iterate of v ↦ 1 + λD_C v is a sup-norm contraction). With τ a greedy selector for u,
u = Σ_t λ^t (1_C K_τ)^t 1, and u dominates this series for every other selector.

**(P)** Let C_n be compact, u_n ≥ 1 usc on C_n with u_n = 1 + λ_n D_{C_n} u_n, λ_n → 1/s, ‖u_n‖ → ∞. Let
g_n = u_n/‖u_n‖ (zero off C_n) and h(x) = limsup_{n→∞, y→x} g_n(y). Then h is usc, 0 ≤ h ≤ 1 and s h ≤ D h
everywhere.

*Proof.* Take x with h(x) > 0 and y_n → x (subsequence) with g_n(y_n) → h(x), y_n ∈ C_n. Let a_n be a maximiser at
y_n. Γ is upper hemicontinuous with compact values, so a subsequence has a_n → a ∈ Γ(x), and
μ_n := K(y_n,a_n,·) → μ := K(x,a,·) weakly. Now g_n(y_n) ≤ 1/‖u_n‖ + λ_n ∫ g_n dμ_n. Let h_N be the usc envelope of
sup_{n≥N} g_n. By Portmanteau, limsup ∫ g_n dμ_n ≤ limsup ∫ h_N dμ_n ≤ ∫ h_N dμ. Let N → ∞ (h_N ↓ h, monotone
convergence). Hence h(x) ≤ (1/s) ∫ h dμ ≤ (1/s) D h(x). ∎

**Consequence.** If moreover h ≠ 0, by (M) choose σ ∈ Σ greedy for h. Then K_σ h = D h ≥ s h, so ρ(K_σ) ≥ s by (S).

### Case 1: some compact C has s := ρ(D_C) ≥ r

(This covers compact X, with C = X, and needs no Polish assumption there.) Take λ_n ↑ 1/s and u_n = 1 + λ_n D_C u_n.
Then ‖u_n‖ → ∞: if ‖u_n‖ ≤ M, then λ_n D_C u_n ≤ u_n − 1 ≤ (1 − 1/M) u_n, so λ_n s ≤ 1 − 1/M, impossible as
λ_n s → 1. Each g_n attains its maximum 1 on the compact C; a limit point x of the maximisers has h(x) = 1. By (P)
and the consequence, ρ(K_σ) ≥ s ≥ r. ∎

### Case 2: ρ(D_C) < r for every compact C

Let u_C = 1 + D_C u_C / r, with greedy selector τ_C. It increases with C.

**(i) sup_C ‖u_C‖ = ∞.** Suppose u_C ≤ M for every compact C, with M ≥ 1. Then
D_C u_C = r(u_C − 1) ≤ θ u_C with θ := r(1 − 1/M) < r. Since D_C is order preserving and positively homogeneous and
u_C ≥ 1, D_Cᵗ1 ≤ D_Cᵗu_C ≤ θᵗu_C ≤ Mθᵗ on C for every t.

Fix x and t. By Proposition 4.3 of the paper there are σ_1, …, σ_t ∈ Σ with Dᵗ1 = K_{σ_1}⋯K_{σ_t}1. So Dᵗ1(x) is the
total mass of the finite measure K(x,σ_1(x),dx_1) K(x_1,σ_2(x_1),dx_2) ⋯ K(x_{t−1},σ_t(x_{t−1}),dx_t) on Xᵗ. X is a
Borel subset of a Polish space, so this measure is tight. Given ε > 0, take a compact set in Xᵗ that carries all but ε
of the mass, and let C be the union of {x} and its coordinate projections. Then C is compact and
D_Cᵗ1(x) ≥ Dᵗ1(x) − ε. Hence Dᵗ1(x) ≤ Mθᵗ for all x and t, so ρ(D) ≤ θ < r = ρ(D). Contradiction. ∎

**Case 2a: for every compact F, sup{‖u_C‖ : C compact, C∩F = ∅} = ∞.** Choose pairwise disjoint compacts
C_1, C_2, … with ‖u_{C_k}‖ ≥ k, each disjoint from the union of the earlier ones. Let σ = τ_{C_k} on C_k and any fixed
selector elsewhere; σ is Borel. Then Σ_t r^{-t} K_σᵗ1 ≥ u_{C_k} on C_k, so this series is unbounded. If ρ(K_σ) < r it
would be bounded. Hence ρ(K_σ) ≥ r. ∎

**Case 2b: there are a compact F and B with ‖u_C‖ ≤ B whenever C∩F = ∅.** By (i) take compact C_n ⊇ F with
‖u_n‖ → ∞, u_n := u_{C_n}. Let m_n := max_F u_n. Fix n, drop the index, and put N = C∖F, Q = 1_N K_τ/r,
R = 1_F K_τ/r. On N we have u = Q u + (1 + R u). Also V := Σ_t Qᵗ1 ≤ B on N: N is a union of increasing compacts C'_j,
each disjoint from F, the sums for C'_j are at most u_{C'_j} ≤ B, and they increase to V. Hence Qᵗu → 0 and
u = Σ_t Qᵗ(1 + R u) ≤ B (1 + L m/r) on N. So ‖u_n‖ ≤ max(m_n, B(1 + L m_n/r)). Therefore m_n → ∞ and
m_n ≥ c‖u_n‖ for a constant c > 0 and large n. So g_n = u_n/‖u_n‖ is at least c somewhere on the fixed compact F,
and h ≠ 0 in (P) with λ_n = 1/r. The consequence gives ρ(K_σ) ≥ r. ∎

## Theorem 4.1(b) with finite A

Let A be finite, G Borel, K any bounded Borel kernel from G to X, and X a Borel subset of a Polish space. Then again
some σ ∈ Σ has ρ(K_σ) = ρ(D).

*Proof.* Put X_a = {x : a ∈ Γ(x)}. Take Polish topologies τ_1 ⊂ τ_2 ⊂ … on X, all with the original Borel sets
(Kechris, §13): τ_1 finer than the original one and making every X_a clopen; τ_{n+1} finer than τ_n and making
x ↦ K(x,a,V) continuous on X_a for every a, for V = X and for every finite union V of members of a countable base of
τ_n. These are countably many Borel functions. Let τ be the topology generated by all τ_n; it is Polish with the same
Borel sets (Kechris, Lemma 13.3). Every τ-open U is an increasing union of sets V_k, each a finite union of base
members of some τ_n. So x ↦ K(x,a,U) = sup_k K(x,a,V_k) is lower semicontinuous on X_a, and the total mass is
continuous. By Portmanteau x ↦ K(x,a,·) is weakly continuous on X_a. With this topology on X and A discrete, Γ is
continuous with compact values and K is weak Feller, while D, Σ and ρ(K_σ) are unchanged. Apply the theorem. ∎

## Not covered

General separable metric state spaces; the nonlinear programs of Theorem 3.3; stability in the pointwise sense.
