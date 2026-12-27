# Two rounds suffice when at most one seller cost is below the third-highest buyer value

Partial result on the Efficient Communication Conjecture of Mao, Paes Leme and Wang (arXiv:2106.02150, §3.4;
ITCS 2022). The conjecture remains open. Model and equilibrium notion (voluntary communication, ties in the
other side's favour, message complexity C) are those of the paper. Paper proof, not machine-checked.

Notation: seller posts a price, buyer buys if value ≥ price; q = belief about the seller's
cost, P = belief about the buyer's value; in odd rounds (counted from the end) the buyer
splits P, in even rounds the seller splits q; splits must not lower either side's payoff; the
sender maximises own payoff, ties in the other's favour.

## C ≤ 2 when at most one seller cost is below the third-highest value

**Theorem.** Let the buyer values be v₁ < … < v_m, w = v_{m−1}, z = v_m, u = v_{m−2}
(u = −∞ if m = 2). Let Θ_S be finite with **at most one cost below u**. Then C(P,q) ≤ 2 for
all priors P, q.

For m = 2 the condition is empty, so this contains Theorem 3.5. For three buyer values it
says C ≤ 2 whenever at most one cost is below v₁; in particular **3×2 with c₂ ≥ v₁ is
settled**, for any number of seller types that satisfies the condition.

### 1.0 Reductions

Restrict to the supports. Δ = z − w, W = P(w), Z = P(z), Γ(μ) = Σ_v μ(v)(v−c)⁺.

* **Costs ≥ w.** Such a type trades only with z (price z), the buyer gets 0 from it, and its
  trade is efficient in every state. So Bob's value is unaffected by them, and in step 4 each
  is split off as its own component with value 0. If no cost is below w, C = 0.
* Let c be the smallest cost (c < w). By assumption every other cost c_j lies in [u, w).
* **W = 0 or Z = 0.** Bergemann–Brooks–Morris (BBM) splits for cost c are then efficient for
  every seller type (each c_j ≥ u prices at w or z, whichever is present), and every c_j type
  gives the buyer 0. So Bob's value is linear in q, its optimum is efficient, C ≤ 1.

Now W, Z > 0, ρ = Z/W, σ₁ = (w−c)/Δ, σ_j = (w−c_j)/Δ, with 0 < σ_j < σ₁ (j ≥ 2). Type 1 is
cost c. In a posterior μ, type j (≥2) prices at w iff μ(z) ≤ σ_j μ(w) (ties to the buyer),
and then the buyer gets Δμ(z); otherwise the buyer gets 0. For type 1 the buyer gets at most
Γ(μ) − R(μ), with equality iff trade is efficient, where R(μ) = max(0, max_{v>c} (v−c)μ[≥v]).

V(P,q) := the buyer's best one-round value. Put L = max(0, max_{c<v≤u} (v−c)P[≥v]),
C₀ = (w−c)W + (z−c)Z, K = ΔW, S̄ = min{ max(0,(C₀−L)/K), ρ, σ₁ },
Φ₀ = Γ(P) − max(L, C₀), h_q(s) = s·Σ_{j≥2: σ_j ≥ s} q_j.

### 1.1 Step 1: a formula for V

  **V(P,q) = q₁Φ₀ + K · max_μ E_μ[h_q(s)] + q₁·min(E_μ s, S̄)**

(the min is applied to the mean), μ ranging over distributions on [0,σ₁] with E_μ s ≤ ρ.

*Upper bound.* Take any split. For posteriors μ with μ(w) > 0 put α = μ(w)/W,
s' = μ(z)/μ(w), s = min(s',σ₁). Then E_α s ≤ ρ. Type j ≥ 2 gives the buyer
Δμ(z)·1{s' ≤ σ_j} = K·α·s·1{s ≤ σ_j}; posteriors without w give 0. For type 1, on posteriors
with w, R(μ) ≥ max((w−c)(μ(w)+μ(z)), (z−c)μ(z)) = (w−c)μ(w) + (z−c)μ(z) − Δμ(w)·s; on
those without w, R(μ) ≥ (z−c)μ(z). Summing, ΣR ≥ C₀ − K·E_α s. Also ΣR ≥ R(P) ≥ L by
subadditivity. So type 1 gets at most Γ(P) − max(L, C₀ − K E s) = Φ₀ + K·min(E s, S̄).

*Attainment.* Take μ with finite support and mean S ≤ min(ρ,σ₁). Put E = Z − SW ≥ 0 and
T = max(L, C₀ − KS). Choose budgets r_A ≥ (w−c)(1+S)W and r_B ≥ (z−c)E with r_A + r_B = T
(possible: the two lower bounds add up to C₀ − KS ≤ T). Split the "low" mass ℓ (values ≤ u)
as ℓ = a + b into
* Â: a together with mass (1+S)W at value w (z is provisionally counted as w),
* B: b together with mass E at value z,

so that R(Â) ≤ r_A and R(B) ≤ r_B. For each low value v_k > c this needs
a[≥v_k] ≤ α_k := r_A/(v_k−c) − (1+S)W and b[≥v_k] ≤ β_k := r_B/(v_k−c) − E.
Here α_k, β_k ≥ 0, both decrease in k, and α_k + β_k = T/(v_k−c) − (W+Z) ≥ ℓ[≥v_k] because
T ≥ L ≥ (v_k−c)P[≥v_k]. So filling greedily from the highest low value,
a[≥v_k] = min(α_k, a[≥v_{k+1}] + ℓ(v_k)), works (low values ≤ c can go anywhere).

Take BBM extremal splits of Â and of B (cost c): efficient, and revenue adds up. Distribute
the pieces of Â over the levels s in supp μ, giving level s the fraction
μ(s)(1+s)/(1+S) of each piece, and in it turn the mass at w into w and z in ratio 1 : s.
Level s then has w-mass μ(s)W and z-mass μ(s)sW. Since s ≤ σ₁, price z earns type 1 no more
than price w ((z−c)s ≤ (w−c)(1+s)), so its revenue and efficiency are unchanged. Type j ≥ 2
gives the buyer Δμ(s)Ws exactly if s ≤ σ_j. Type 1 gives the buyer at least Γ(P) − T. In the
pieces of B (no w) every c_j prices at z, efficiently, and the buyer gets 0 from it. ∎

### 1.2 Step 2: nested indifference weights

Set θ₁ = σ₁, θ_j = σ_j. For weights ω on the types, U_ω(s) = Σ_{θ_x ≥ s} ω_x and
B(ω) = max_{μ: E s ≤ ρ} E_μ[s·U_ω(s)], s ∈ [0,σ₁].
For a set X of types let t_X = min_{x∈X} θ_x and let u^X be the probability vector on X with
U(θ_x) = t_X/θ_x for x ∈ X (this is the distribution q^X of Theorem 3.5). Then
s·U_{u^X}(s) ≤ min(s, t_X), with equality for s ≤ t_X and for every s = θ_x, x ∈ X.

Any ω ≥ 0 is Σ α_i u^{X_i} with nested X₁ ⊋ X₂ ⊋ … (Lemma 3.6), so t_i is nondecreasing.
**B is linear on this decomposition:** B(ω) = Σ α_i min(t_i, ρ). "≤" is clear. For "≥" one
common μ serves all i: the point ρ if ρ ≤ t₁; the point t_last if all t_i ≤ ρ (it is a
threshold of a type in every X_i); and if t_k ≤ ρ < t_{k+1}, the mixture of t_k and t_{k+1}
with mean ρ (for i ≤ k both are thresholds of types in X_i, giving t_i; for i > k both are
≤ t_i, giving ρ). ∎

### 1.3 Step 3: the seller's split

Write min(E s, S̄) = min_{λ∈[0,1]} [λ E s + (1−λ)S̄]. The resulting game between μ (only the
finitely many points 0, θ_x, ρ∧σ₁ matter) and λ is bilinear, so it has a saddle point
(μ*, λ*): V = q₁Φ₀ + K[q₁(1−λ*)S̄ + B(ω)] with ω = (λ*q₁, q₂, …), μ* optimal for B(ω),
and λ* > 0 ⇒ E_{μ*} s ≤ S̄.

Decompose ω = Σ α_i u_i as in step 2 and put τ_i = min(t_i, ρ). The split of q is:
**u_i with probability α_i, and "type 1 for sure" with probability (1−λ*)q₁.** It sums to q.

μ* is optimal for B(ω) = Σ α_i τ_i and E_{μ*}[s U_{u_i}] ≤ τ_i term by term, so each term is
an equality. Hence if λ* > 0 (and only then can u_i contain type 1):
τ_i = E_{μ*}[s U_{u_i}] ≤ E_{μ*} s ≤ S̄.

Therefore, by step 1, V(P,u_i) = (u_i)₁Φ₀ + Kτ_i, attained at the single level τ_i:
"≤" because min(E s,S̄) ≤ E s; "≥" because the point τ_i gives
(u_i)₁·min(τ_i,S̄) + (1−(u_i)₁)τ_i, and either (u_i)₁ = 0 or τ_i ≤ S̄. **This optimal split is
efficient**, since τ_i ≤ t_i ≤ σ_j for every j in the support. "Type 1 for sure" has value
Φ₀ + KS̄, also efficiently. Adding up:

  **Σ (probability × V(P, component)) = V(P,q).**

### 1.4 Step 4: conclusion

At each component q' an efficient split is optimal for the buyer, so (ties favour the
seller) π_S¹(P,q') = W*(P,q') − V(P,q') and π_B¹ = V(P,q'). The split of step 3 is therefore
voluntary at round 2: the buyer keeps exactly V(P,q), and the seller gets
W*(P,q) − V(P,q) ≥ π_S¹(P,q). Round 1 splits are always voluntary (π_S⁰ is convex in P).
Hence π_S² ≥ W* − V and π_B² ≥ π_B¹ = V, so π_S² + π_B² = W*. **C ≤ 2.** ∎

