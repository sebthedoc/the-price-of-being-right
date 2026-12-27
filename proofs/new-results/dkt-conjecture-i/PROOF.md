# Daley, Kreinin and Trengove Conjecture I for the mean wait in the GI/GI/1 queue is false: proof

Status: Paper proof with an interval-arithmetic certificate, checked by an independent AI reviewer; not machine-checked, not refereed. We claim no priority.

Notation: EU = 1, v = c_a² (arrival variance), service mean ρ, variance σ². K = {U ≥ 0, EU = 1, Var U ≤ v}.
F0(w) = {0 w.p. w/(1+w), 1+w w.p. 1/(1+w)}; F0 = F0(v). H(F) = E W(F, constant service ρ) = Σ_n E(S_n^+)/n.
D\* = sup H over arrival laws with variance v.
\*\*DKT-I:\*\* sup over (F,G) of E W = D\* + σ²/(2(1-ρ)).

## Theorem

Theorem. In the GI/GI/1 queue with independent i.i.d. nonnegative interarrival and service sequences, normalize the mean interarrival time to one. Write v for the interarrival variance, rho for mean service, and D\* for the supremum of the stationary mean wait over interarrival laws with these moments and deterministic service rho. At rho = (1+v)/5, for v in {1/135, 1/150, 1/1000} and for every sufficiently small positive v, the supremum over both laws with service variance sigma² strictly exceeds D\* + sigma²/[2(1-rho)] whenever sigma² >= t², where t = (1-rho)(15/16)v⁴/(1+v)⁵. This disproves Daley, Kreinin and Trengove's Conjecture I. The excess is bounded below by (5/128 - o(1))v⁸ as v tends to zero.

Corollary, for each fixed integer m ≥ 3: at rho = (1+v)/m, the leading gain of D\* over F0(v) is (m/16)v^(2m-2) as v tends to zero, where F0(v) is the arrival law with mass v/(1+v) at 0 and mass 1/(1+v) at 1+v.

The gap is tiny: a certified lower bound of about 8·10⁻²⁰ at v = 1/135, against a mean wait of about 0.0015. It is a disproof, not a practical effect.

Here t = (1-ρ)(15/16)v⁴/(1+v)⁵ is the service threshold (m = 5).

## Proof

Put ρ = (1+v)/m, m ≥ 3, so ρ < 1/2 for small v. Let L(θ) = (v + e^(-θ(1+v)))/(1+v), θ = ln((m-1)/v),
z = e^(θρ) L(θ) → 0.

0. A priori bounds, all F in K. E e^(-θU) ≤ L(θ): the quadratic through (0,1) and tangent to e^(-θu) at 1+v lies
above it on [0,∞) and has a nonnegative leading coefficient. Hence, with T_k a sum of k copies of U,
P(T_k < x) ≤ e^(θx) L^k. Also H is weakly continuous on the compact set K (each term is bounded and continuous,
and the tail is uniform). So H has a maximiser F\* on K, and D\* ≤ H(F\*).

1. Dual certificate. The derivative of H towards G is ∫φ d(G-F\*), where φ(u) = Σ_{n≥1} E(nρ - T_{n-1} - u)^+
and T is built from F\*. So F\* maximises the linear functional ∫φ dG over K. By moment-problem duality (Slater
holds) there is q(u) = α+βu+γu², γ ≥ 0, with q ≥ φ on [0,∞) and q = φ on supp F\*.
Write φ(u) = (ρ-u)^+ + r(u), where r = terms n ≥ 2 is convex and decreasing, and
  r(0) ≤ ε1 := ρ e^(θρ) Σ_{k≥1}(k+1) z^k,   r(u) ≤ ρ e^(θ(ρ-u)) Σ_{k≥1} k z^k for u ≥ ρ.
Put Φ = E φ(U\*) = Σ_n E(nρ-T_n)^+. Then Φ ≤ ρv/(1+v) + ρ Σ_{n≥2} n z^n. (For n = 1: (ρ-u)^+ ≤ ρ(1-u/(1+v))².)
- q cannot be linear, nor have its vertex at c < 0: since q ≥ φ ≥ 0 and q(0) ≥ ρ, that would give E q ≥ ρ > Φ.
  So q = γ(u-c)² + d with c ≥ 0 and d ≥ 0.
- E q(U\*) = Φ and E(U\*-c)² ≥ (1-c)², so γ(1-c)² ≤ Φ. Also q(0) ≥ ρ gives γc² ≥ a := ρ - Φ.
  With κ = √(Φ/a): c lies in [1/(1+κ), 1/(1-κ)] =: [c_lo, c_hi] and γ ≥ a(1-κ)² =: γ_lo.
- A contact point u < ρ satisfies g(u) := γ_lo(c_lo-u)² - (ρ-u) - ε1 ≤ 0. g is convex and increasing, so if
  g(u_hi) > 0 then u < u_hi.
- Some contact lies in [0,u_hi]; otherwise all mass is above ρ and H(F\*) = 0 < H(F0). At that point
  γ ≤ γ_hi := (ρ+ε1)/(c_lo-u_hi)². On [0,u_hi], (q-φ)' ≥ 2γ(u-c) + 1 ≥ 1 - 2γ_hi c_hi > 0.
  So the only short atom is exactly 0.
- A contact u ≥ ρ satisfies γ_lo(u-c)² ≤ r(u). Hence |u-c| ≤ w. Iterating with r(c_lo - w) sharpens w.

So F\* = {0 with mass q} + p·(law of b0 + Z), with EZ = 0, |Z| ≤ 2w → 0 and Var Z = s². With v0 := q/p we get
b0 = 1+v0 and Var U\* = v0 + p s² ≤ v. F\* is F0(v0) with its long atom slightly spread. Set β = v - v0 ≥ p s².

2. The gain from spreading. H(F\*) = H(F0(v0)) + Δ, with Δ = Σ_n E[(x - Y)^+ - x^+]/n, where K ~ Bin(n,p) counts
the long gaps, Y is the sum of K copies of Z, and x = nρ - K b0 = (n-mK)ρ + Kβ.
- n ≠ mK and K < K\* := ρ/(v+2w): |Y| < |x| and E[Y|K] = 0, so the term is exactly 0.
- n = mK: x ≥ 0, so the term is at most E Y^- = E|Y|/2 ≤ √K s/2. K = 1 gives at most p q^(m-1) s/2.
  All K ≥ 2 give at most (s/2)·y²/((1-y)m), with y = (m^m/(m-1)^(m-1)) v^(m-1).
- K ≥ K\*, n ≠ mK: nonzero only if n lies in K[m-e1, m+e2], e1 = (v+2w)/ρ, e2 = 2w/ρ. Each term is at most
  √K s C(n,K) q^(n-K)/n. With z2 = 2^(m+e2) v^(m-1-e1) and K0 = floor(K\*) ≥ 2, the sum is at most s·tail,
  tail = Σ_{j≥K0} ((e1+e2) j + 1) z2^j.
So Δ ≤ A s, with A = v^(m-1)/2 + y²/(2m(1-y)) + tail = v^(m-1)(1+o(1))/2.

3. The price of spreading. For 0 ≤ w < w' ≤ v, [H(F0(w')) - H(F0(w))]/(w'-w) ≥ Lc := ρ/(1+v)² - z3/((1-z3)(1-2v)), with z3 = 2^(m/(1+v)) v^(m/(1+v)-1). (Finite differences: the derivative need not exist at kinks of the payoff; the derivative statements below hold piecewise.)
(n = 1 gives ρ/(1+w)². For n ≥ 2 the binomial weights of nonzero terms increase with w. The only negative part is
from -K(1+w), bounded by Σ_K Σ_{n ≥ mK/(1+v)} (K/n) C(n,K) v^(n-K).)
Hence H(F0(v0)) ≤ H(F0) - Lc·β ≤ H(F0) - Lc s²/(1+v).

Upper bound. D\* ≤ H(F0) + max_s (A s - Lc s²/(1+v)) = H(F0) + A²(1+v)/(4 Lc) = H(F0) + (m/16)v^(2m-2)(1+o(1)).

Matching lower bound (Corollary). Take Z = ±s with s = m v^(m-1)/4. All terms of Δ are ≥ 0 (Jensen), the term
n = m, K = 1 is at least p q^(m-1)(s - p s²)/2, and the finite-difference slope of H(F0(w)) tends to ρ.

4. The service side does better. Keep arrivals F0 and take service B = ρ ± t (fair signs). By Jensen every term of
H(F0,B) - H(F0) is ≥ 0. At n = m with one long gap, nρ - (1+v) = 0 exactly, so all m service times act at the
kink: the gain is at least p q^(m-1) t c_m, where c_m = E(sum of m signs)^+, p = 1/(1+v), q = v/(1+v). Taking
t = (1-ρ) p q^(m-1) c_m,
  E W(F0,B) - Var B/(2(1-ρ)) - H(F0) ≥ (1-ρ)(p q^(m-1) c_m)²/2 = (1-1/m)(c_m²/2) v^(2m-2)(1+o(1)).
For m = 5, c_5 = 15/16 and the coefficient is 0.3515625 > 5/16 = m/16.

Realising σ². Add a rare large service time to B (Daley's formula; proved as Propositions 1 and 3 of arXiv
2612.14595, which I read): sup E W ≥ E W(F0,B) + (σ² - Var B)/(2(1-ρ)). Subtract D\* + σ²/(2(1-ρ)). ∎

Why it works: the zero gap is pinned at the boundary, so the arrival side can spread only the one long gap on the
resonant path, while service variability spreads all m steps.
