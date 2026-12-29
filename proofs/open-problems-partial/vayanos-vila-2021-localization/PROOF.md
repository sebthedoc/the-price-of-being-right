# Preferred habitat with very risk-averse arbitrageurs: statements and proofs

Vayanos and Vila (VV), Econometrica 89(1), 2021. Ray, Droste and Gorodnichenko (RDG), Journal of Political Economy 132(9), 2024. Marks: PROVED (proof below), PROVED (certificate) (proof below plus an interval computation in habitat_check.py, part A), NUMERICS (floating point, not a result), CONJECTURE. Only parts of Theorem 8 are checked in Lean (HAB.lean). No human expert has reviewed this text.

## 1. Model

Maturities τ in (0,T), T finite or infinite. Short rate and K demand factors, q = (r, β1..βK), dq = -Γ(q - q̄)dt + Σ dB, S = ΣΣ' positive definite. Habitat demand intercept θ0(τ) + Σ θk(τ)βk, slope α(τ) ≥ 0. Arbitrageurs: mean-variance, risk aversion a. Log price -[A(τ)'q + C(τ)] with A = (A_r, A_1..A_K).

VV eq. (36)-(37):

    A' + M A = E,  A(0) = 0,  E = (1,0..0)',
    M = Γ' + a ∫ (α A - Θ) A' dτ S,        Θ = (0, θ1..θK)'.          (FP)

Yield loading on factor k is A_k(τ)/τ.

 Primes: in A' + MA = E the prime is d/dτ; Γ', Θ' and the prime on the last A in (FP) mean transpose.

Notation: <g,h> = ∫ α g h dτ, ||g||² = <g,g>, f_k = θ_k/α (the loading under segmentation), J_ij = <A_i,A_j>.

Standing assumption: α bounded, not zero; either supported on (0,T) with T finite, or α ≤ C e^(-δτ) with δ > 0; f_k in L²(α) and θ_k bounded near 0. When T is infinite an equilibrium has loadings with |A(τ)| ≤ C e^(ρτ) for some ρ < δ/2.

## 3. Statements

Limit system (L). Find c in R^K and a K×K matrix Q such that B solving B' = c + QB, B(0) = 0 satisfies B_k = P_V f_k, where V = span{1, B_1..B_K} and P_V is the projection in L²(α). Equivalently H(c,Q) = (<B_k - f_k, 1>, <B_k - f_k, B_j>) = 0. Call a solution nondegenerate if 1, B_1..B_K are linearly independent in L²(α), DH is invertible and (T infinite) the growth condition holds. Γ, S and a do not appear.

Theorem 1 (limit). PROVED. Let (c,Q) be a nondegenerate solution, s0 = 1/(S^-1)_00, P1 the projection of 1 on span{B_k}, m* = (s0 ||1 - P1||²)^(1/3), μ* the coefficients of P1 = μ*'B, u* = (1 - P1)/m*. There are a0 and C such that for a ≥ a0 (FP) has an equilibrium, continuous in a, with M = [[m a^(1/3), μ'],[d a^(1/3), D]] and (m, μ, d, D) → (m*, μ*, -c m*, -Q - c μ*'), the only one near that point. On every bounded maturity interval

    |A_k - B_k| ≤ C a^(-1/3),   |a^(1/3) A_r(τ) - [u*(τ) - e^(-m* a^(1/3) τ)/m*]| ≤ C a^(-1/3).

So short-rate shocks live in a boundary layer of width a^(-1/3), and demand loadings converge to projections, which is not segmentation unless the f_k themselves are such a system.

Theorem 2 (bounds for every equilibrium). PROVED. Γ = diag(κ_i), κ_i ≥ 0, S = diag(σ_i²), α nonincreasing. For every a > 0 and every equilibrium: ||A_r|| ≤ (||1||/(a σ0²))^(1/3); a Σ_{j≥1} σ_j² J_0j² ≤ ||1|| ||A_r||; and the norms ||A_k|| are bounded uniformly in a ≥ 1. In particular, under these assumptions (diagonal Γ and S, α nonincreasing), short-rate shocks localize at maturity zero for every K, in the sense ||A_r|| → 0 in L²(α); the theorem alone says nothing pointwise. (VV state the localization for K ≤ 2.)

Theorem 3 (every strong limit). PROVED. Same assumptions as Theorem 2. If a_n → ∞ and the demand loadings of equilibria converge in L²(α) to B with 1, B_1..B_K linearly independent, then B solves (L), and m, μ, d, D converge to the values of Theorem 1.

Theorem 4 (existence for (L)).
(a) PROVED. K = 1, α continuous at 0 with α(0) > 0, ∫ over (T-η,T) of α positive for every η > 0 if T is finite, α = α0 e^(-δτ) if T is infinite, f continuous at 0 with <f,1> > 0 and f(0) < <f,1>/(2<1,1>) (for instance any θ ≥ 0 with θ/α → 0 at 0). Then (L) has a solution B = β(1 - e^(-λτ))/λ (read βτ when λ = 0), and equilibria exist for all large a. The method is VV's for (A.92).
(b) PROVED. α = α0 e^(-δτ), λ_1..λ_K distinct, nonzero, > -δ/2, and f_1..f_K a basis of {g in span(1, e^(-λ_j τ)) : g(0) = 0}. Then B = f solves (L) and is nondegenerate. So for every K there is a branch of equilibria whose factor loadings tend to segmentation. By the implicit function theorem applied to H, shapes f_k near these in L²(α) also have nondegenerate solutions; Theorem 1 applies to them when θ_k is bounded near 0.

Theorem 5 (demand intercept shocks). PROVED. Let θ0 change by Δθ0, a finite measure supported away from 0 (and compactly supported if T is infinite), or α h with h in L²(α). Along the branch of Theorem 1 the change of C converges to u = ∫0^τ v, where v in V solves <∫0^· v - h, w> = 0 for all w in V, h = Δθ0/α. When α is nonincreasing this v exists and is unique, and the convergence holds uniformly on bounded intervals of (0,T). The convergence is claimed only for nonincreasing α (it uses that the limit matrix is invertible).

Proposition 10. PROVED. α nonincreasing, Δθ0 a nonzero nonnegative measure as in Theorem 5, for instance a point mass. Then the limit response u of Theorem 5 is zero only at isolated maturities. So on any compact set of maturities away from those zeros the yield change u/τ stays away from zero along the equilibria of Theorem 1.

Theorem 6 (display (29) fails for large a). PROVED (certificate). α = e^(-τ/10), θ_s = τ(1/2)² e^(-τ/2), θ_l = τ(1/5)² e^(-τ/5) (RDG's family and their θ1 values), any Γ and positive definite S, T = ∞ or T = 30. There are equilibria for all large a with A_s > 0 and A_l > 0 at the two maturities compared, and A_l/A_s lower at 20 years than at 10 (T = ∞), lower at 22 than at 12 (T = 30). Hence (29) fails with τ* the lower and τ the higher maturity.

| T = ∞ limit, τ | 1 | 5 | 10 | 20 | 30 |
|---|---|---|---|---|---|
| B_long/B_short | 0.207 | 0.736 | 6.389 | 3.661 | 3.832 |

Exponents 0.28821 ± 0.35573 i (T = ∞), 0.31669 ± 0.31546 i (T = 30). NUMERICS: this is the only limit solution found, and the branch from a = 0 (κ = 1.082, 1.367, 1.367, S = I, T = ∞) reaches it after two folds. The theorem gives existence of such equilibria; that they lie on the branch from a = 0 is numerical only, here and in Theorem 7(c), (d).

Theorem 7 (the Appendix E definition).
(a) PROVED. K = 2, T infinite (for finite T: the transforms of the exponential formulas taken over (0,∞)), and s, t > s0 = max(0, -Re u, -Re v), where -u, -v are the eigenvalues of Q. The limit Laplace averages are N_k(s)/Π(s) with N_k affine and Π(s) = s(s+u)(s+v) > 0, so A_s(s)A_l(t) - A_l(s)A_s(t) = D (s - t)/(Π(s)Π(t)). The ordering in cross-multiplied form holds for all s > t > s0 or fails for all of them, according to the sign of one number D.
(b) PROVED. Let (B_s,B_l) solve (L) with 1, B_s, B_l independent, u, v real (equal or not), f_s, f_l ≥ 0 and neither zero in L²(α), and f_l/f_s, with values in [0,∞] where not both vanish, nondecreasing and not constant on the support of α. Then D > 0: the cross-multiplied ordering holds. It equals B_s(s,t) > B_l(s,t) whenever A_s(t)A_l(t) > 0.
(c) PROVED (certificate). Inside their family with θ1 = 1 and 0.2, δ = 0.1: exponents 0.5348, 1.4583 are real, A_s(s) < 0 for small s and > 0 for large s, A_l(s) > 0. So B_s(s,t) < 0 < B_l(s,t) for suitable s > t. The sign change of the limit A_s is at s* ≈ 0.0057 per year, and the reversal needs t < s*: a Laplace weight e^(-tτ) that reaches out to maturities of the order of 175 years and beyond. So the printed definition of "local" fails, along equilibria for all large a. NUMERICS: the branch from a = 0 reaches exactly this solution, without folds.
(d) PROVED (certificate). With complex exponents D can be negative although θ_l/θ_s is nondecreasing in the monotone likelihood ratio sense: the two supports are disjoint and every short-factor maturity lies below every long-factor maturity, so the ratio is 0 and then infinite. A strictly positive, strictly increasing ratio with D < 0 is not shown. α = e^(-τ/20); hats of half-width 1/2: f_s at 2 and 5 years with heights 0.801, 1.637; f_l at 7 and 8.5 years with heights 0.781, 2.217 (exact values: kernel pairings, each θ integrates to 1). The limit solution with exponents 1/4 ± i is nondegenerate, both Laplace averages are positive for all s > 0, and B_s(s,t) < B_l(s,t) for all s > t > 0: the reverse of "local". So there are equilibria for all large a with the ordering reversed, for all s > t in any given compact range of positive values. These shapes are not identical apart from location, so they are outside RDG's Assumption 3.
Caveat for (d): the same shapes have other limit solutions (at least four real ones, NUMERICS). The branch from a = 0 goes to exponents 0.0056 ± 0.504 i (NUMERICS); there D > 0 but A_l(s) changes sign, so the printed definition fails there too, for all s > t beyond a point (PROVED (certificate) for that limit solution).

Theorem 8 (many factors). α = α0 e^(-δτ), V = span(1, e^(-λ_j τ), j ≤ K) with distinct λ_j > 0, Π the projection on V, u_K(h) the limit response of Theorem 5 (these are the V of Theorem 4(b)).
(a) PROVED. u_K(h) = Πh + (Πh)(0) (τ - Πτ)/(Πτ)(0), with ||τ - Πτ||/|(Πτ)(0)| = sqrt(α0/δ). Hence for every K
    | ||u_K(h) - h|| - sqrt(α0/δ) |(Πh)(0)| | ≤ ||h - Πh||.
(b) PROVED. If the V_K increase and are dense in L²(α) (Müntz: Σ (λ_j + δ/2)/((λ_j + δ/2)² + 1) = ∞), then for h in L²(α): u_K(h) → h if and only if (Π_K h)(0) → 0. Here (Πh)(0) is the value at maturity zero of the best approximation of the shock by the factor space.
(c) PROVED. Let h be locally absolutely continuous on [0,∞) (C¹ suffices), so that h(0) is defined. If h and h' are in L²(α) and h(0) = 0, then ||u_K(h) - h|| ≤ (8/δ) dist(h', V_K) for every K. If moreover the V_K increase and are dense in L²(α), then for every such h with h, h' in L²(α), ||u_K(h) - h|| → sqrt(α0/δ)|h(0)|, so every such shock with h(0) = 0 localizes fully. At maturity zero itself the failure for h(0) ≠ 0 is immediate, since u_K(h)(0) = 0 for every K; the content of the limit is the size of the mean-square miss. Density is needed: for λ_j = 4^j the closure of the union of the V_K, plus the line of τ, is still a proper closed subspace, so some smooth compactly supported h lies at a positive distance from it, and ||u_K(h) - h|| is at least that distance.
(d) PROVED. There are h in L²(α) with limsup ||u_K(h)|| = ∞. Full localization for all shocks is false for every such family. The h comes from the uniform boundedness principle applied to kernel functions of the value at maturity zero, which concentrate there; it is a rough square-integrable shock, not a smooth one.
(e) PROVED. λ_j = jc, b = δ/c - 1, x1 = e^(-cτ1), point shock of size 1 at τ1. The response u_K(τ)/τ at long maturities tends to
    p_K = (-1)^K c² (K+b+1) P_K^(1,b)(2 x1 - 1) (b+1)_(K+1)/(K! α0),       
(P Jacobi), and |p_K| is of exact order K^(b+3/2) along a subsequence. If δ > c/2 the response at τ1 is O(K), so along a subsequence the ratio long end/origin is unbounded: for those K the largest effect of a shock at τ1 is not at τ1. Caveat: the growth is at the long end τ → ∞, where α = α0 e^(-δτ) is negligible, so these are maturities with almost no habitat demand and almost no weight in L²(α).

(f) PROVED. λ_j = jc, the same point shock. For every smooth φ with compact support in (0,∞), <u_K, φ> → φ(τ1). So u_K converges weakly to the segmentation response: the failure in (e) is pointwise (a large effect escapes to long maturities), not visible in smooth averages over fixed windows.

 For (e) at finite a: a point mass is allowed in Theorem 5, so for each K the response converges to u_K on bounded maturities as a → ∞. Since u_K(τ)/τ → p_K, one can pick a fixed long maturity where it exceeds the response at τ1, and the same then holds for a ≥ a0(K). The failure is for the point mass itself, or for shocks that sharpen as K grows. A fixed smooth bump localizes as K grows, by (c).

What this says about "we expect full localization". True, when a goes to infinity first and then the number of factors, on the equilibria of Theorem 4(b) with exponential shapes: a shock with h' square integrable that vanishes at maturity zero ends up moving only the maturities it hits, in mean square, and a point shock does so in smooth averages. Not true there: with δ > c/2 the largest effect of a point shock does not stay at its own maturity, and some square-integrable shocks do not localize at all. Nothing is shown for other equilibria, other factor shapes or other orders of the limits, and these exponential shapes are one increasingly collinear nested family.

Proposition 9 (multiplicity). PROVED (certificate).
(a) RDG shapes, a = 147.5, κ = (1.082, 1.367, 1.367), S = I, T = ∞: three distinct equilibria (M_00 = 6.2180, 4.9965, 5.7366).
(b) α = e^(-τ/10), one factor, f a sum of hats of half-width 1/2 at 2.5, 22, 26, 32 years with positive heights 0.0761, 0.0793, 1, 0.4926: (L) has three nondegenerate solutions, λ = 1/36, 1/9, 2/3. Hence at least three equilibria for every large a. Multiplicity does persist.
For the RDG shapes themselves only one limit solution was found, so their triple at 147.5 is a pair of folds that does not seem to persist (NUMERICS).

## 4. Proofs

### 4.1 Theorem 1

Put ε = a^(-1/3), u = A_r/ε, x = (m, μ, d, D) with M = [[m/ε, μ'],[d/ε, D]], m > 0. The ODE is exactly

    ε u' = 1 - m u - μ' A_d,     A_d' = -d u - D A_d,     u(0) = 0, A_d(0) = 0.

Exact decoupling. For small ε the equation -m h' - μ' + ε h'(d h' + D) = 0 has a solution h(ε,x) analytic near ε = 0 with h(0) = -μ/m. Let h0 = 1/(m - ε h'd) and z = u - h0 - h'A_d. A direct computation gives ε z' = -(m - ε h'd) z, z(0) = -h0, so z = -h0 e^(-m̃τ/ε) with m̃ = m - ε h'd. Then A_d' = c_ε + Q_ε A_d + d h0 e^(-m̃τ/ε), with Q_ε = -D - d h', c_ε = -d h0. Hence A_d = B_ε + O(ε), where B_ε' = c_ε + Q_ε B_ε, B_ε(0) = 0, and u = h0 + h'A_d - h0 e^(-m̃τ/ε). The estimates are uniform for x near a point, with derivatives in x. For T infinite: since 1 and the B_j are independent, (Q,c) is controllable, every exponential mode of Q appears in B, and the growth condition is max Re spec(Q) < δ/2, which is open in x.

Equations. (FP) says Z := <αA - Θ, A'> (as a matrix of integrals) equals ε³ W, W = (M - Γ')S^-1. With R = S^-1: εW_00 = m R_00 + O(ε), εW_0j = O(1), εW_k0 = d_k R_00 + O(ε), εW_kj = d_k R_0j + O(ε). The entries of Z are Z_00 = ε²||u||², Z_0j = ε<u,A_j>, Z_k0 = ε<A_k - f_k, u>, Z_kj = <A_k - f_k, A_j>. So (FP) is equivalent to

    E1: ||u||² - εW_00 = 0
    E2: <u, A_j> - ε (εW_0j) = 0
    E3: <A_k - f_k, u> - ε (εW_k0) = 0
    E4: <A_k - f_k, A_j> - ε² (εW_kj) = 0.

Call the left sides F(x,ε). The exponential term has L²(α) norm O(ε^(1/2)) and enters the integrals against bounded or L² functions with contributions that vanish with ε, together with their x-derivatives (its derivative is (τ/ε)e^(-m̃τ/ε) times a bounded factor, L² norm O(ε^(1/2))). So F and D_xF extend continuously to ε = 0, and F(x*,ε) → F(x*,0). Since A_j = O(τ) and θ_k is bounded near 0, F(x*,ε) - F(x*,0) = O(ε), which gives the stated rate. In comparing u with its limit, |e^(-m̃τ/ε) - e^(-m*τ/ε)| ≤ |m̃ - m*| (τ/ε) e^(-cτ/ε) = O(|m̃ - m*|) = O(ε) for 0 < c ≤ min(m̃, m*), because x(ε) - x* = O(ε).

At ε = 0. Change variables to (m, μ, c, Q) with c = -d/m, Q = -D + dμ'/m. Then B = B_0 depends on (c,Q) only and u = (1 - μ'B)/m. E2: <1 - μ'B, B_j> = 0, so μ'B = P1. E4: <B_k - f_k, B_j> = 0. E3 with E4: <B_k - f_k, 1> = 0. E4, E3 are H(c,Q) = 0. E1: ||1 - P1||²/m² = m R_00, so m = m*. Jacobian: the combinations (E4, m E3 + Σ μ_j E4_kj) are H and depend on (c,Q) only; E2 has derivative -G/m in μ (G the Gram matrix of B) and zero derivative in m at the solution; E1 has zero derivative in μ at the solution and derivative -3R_00 in m. The Jacobian is block triangular, invertible because DH and G are. The implicit function theorem for F continuous in ε with D_xF continuous gives a unique x(ε) near x*, continuous, with |x(ε) - x*| ≤ C|F(x*,ε)|. The growth condition is open (above), so the integrals converge. ∎

Lemma (nondegeneracy in exponent form). Let B_k = Σ β_kj φ_j, φ_j = 1 - e^(-u_j τ), with u_j distinct and nonzero and 1, B independent. Let F_k(u) = (P_V(u) f_k)(0). If u solves F = 0 then (c,Q) is nondegenerate if and only if dF/du is invertible.
Proof. c = βu, Q = -β diag(u) β^-1 and (u,β) → (c,Q) is a local diffeomorphism under the assumptions. H = 0 is equivalent, by an invertible change depending smoothly on (u,β), to R_k = <B_k - f_k, (1,φ)> = 0, and at a zero the derivative of the change drops out. With G the Gram matrix of (1,φ) and β̄_k(u) the coefficients of P_V f_k, whose constant term is F_k(u): R_k = G[(0,β_k) - β̄_k(u)]. Its derivative in (δu,δβ) is injective exactly when dF δu = 0 forces δu = 0. ∎

 Complex exponents come in conjugate pairs. Then read <g,h> = ∫ α g h without conjugation (bilinear), so that F is holomorphic in u and the identities above hold with complex β. The real unknowns (c,Q) correspond to conjugate-symmetric (u,β), a real form of the complex space. F commutes with conjugation, so its complex derivative is the complexification of the real one, and one is invertible exactly when the other is. This is why a nonsingular complex derivative in C² certifies nondegeneracy (Theorems 6, 7(d)).

### 4.2 Theorem 2

Row 0 of M is M_0j = κ0 δ_0j + a σ_j² J_0j. Multiply A_r' = 1 - Σ_j M_0j A_j by α A_r and integrate. A is in L²(α) by the growth condition and A' = E - MA, so A' is in L²(α) as well and the limit R → ∞ below exists. Because α is nonincreasing, ∫α A_r A_r' = ∫α d(A_r²)/2 ≥ 0 (integrate by parts on (0,R): the boundary term at R is nonnegative, -∫A_r² dα/2 ≥ 0). So

    κ0 J_00 + a Σ_j σ_j² J_0j² ≤ <1, A_r> ≤ ||1|| J_00^(1/2).

This gives the first two bounds. For k ≥ 1, M_kj = κ_k δ_kj + a σ_j² (J_kj - N_kj), N_kj = <f_k, A_j>, and the same computation gives Σ_j σ_j² J_kj² ≤ Σ_j σ_j² N_kj J_kj, hence Σ_j σ_j² J_kj² ≤ Σ_j σ_j² N_kj² ≤ ||f_k||² Σ_j σ_j² J_jj. So σ_k² J_kk² ≤ ||f_k||² Σ_j σ_j² J_jj. The j = 0 term is bounded for a ≥ 1. With v_k = σ_k J_kk, k ≥ 1, this reads |v|² ≤ F²(const + |σ||v|), F² = Σ||f_k||², so |v| is bounded. ∎

### 4.3 Theorem 3

Let r_n = a^(1/3)A_r, bounded in L²(α) by Theorem 2; pass to a subsequence with weak limit R. Theorem 2 gives J_0j = O(a^(-2/3)), so <r_n, A_j> → 0 and <R, B_j> = 0. Row 0: A_r' = 1 - m_n r_n - Σ_j μ_nj A_j with m_n = M_00 a^(-1/3) bounded and μ_nj = M_0j. Test with smooth functions φ supported in compact subsets of the support of α, where α is bounded below: ∫A_r'φ = -∫A_r φ' → 0. Since 1, B_j are independent we can choose φ dual to the B_j, which shows μ_n bounded. In the limit 1 = mR + μ'B. Independence gives m > 0 and R = (1 - μ'B)/m ≠ 0, and <R,B_j> = 0 gives μ'B = P1. Now R, B_1..B_K are independent (R is nonzero and orthogonal to B). Demand rows: A_k' = -(M_k0 a^(-1/3)) r_n - Σ M_kj A_j. Testing with φ dual to (R,B) shows that (M_k0 a^(-1/3), M_kj) is bounded. Let the support of α be (0,T0). For b < T0 we have α ≥ α(b) > 0 on (0,b), so r_n and the A_j are bounded in L²((0,b), dτ) down to 0; hence so is A_k', the A_k with A_k(0) = 0 are equicontinuous on [0,b], the convergence is uniform there, B(0) = 0, and in the limit B' = c + QB. (Testing with smooth φ means integrating against dτ; this is <·, φ/α> with φ/α in L²(α).) Finally <A_k - f_k, A_j> = (M_kj - κ_k δ_kj)/(a σ_j²) → 0 gives <B_k - f_k, B_j> = 0, and <A_k - f_k, r_n> = a^(1/3)(M_k0)/(a σ0²) = O(a^(-1/3)) gives <B_k - f_k, R> = 0, hence <B_k - f_k, 1> = 0. It remains to identify m (weak convergence of r_n gives only m ≥ σ0²||R||²). Note M_00 = κ0 + aσ0²J_00, so m_n = σ0²||r_n||² + o(1). The first inequality of 4.2 keeps a σ0² J_00² ≤ <1,A_r>, which in scaled form is σ0²||r_n||⁴ ≤ <1,r_n>. Pass to a further subsequence with ||r_n||² → L = m/σ0² > 0. Then σ0²L² ≤ <1,R>, and <1,R> = <1, 1 - P1>/m = ||1 - P1||²/m = m||R||². So σ0²L² ≤ σ0²L||R||², that is L ≤ ||R||². With weak convergence this gives r_n → R strongly, and m = σ0²||R||² = σ0²||1 - P1||²/m², so m³ = σ0²||1 - P1||². Hence m, μ, c, Q are determined by B and the whole sequence converges. ∎

### 4.4 Theorem 4

(a) Let φ_λ = (1 - e^(-λτ))/λ, e_λ = 1 - Π_λ 1 with Π_λ the projection on φ_λ, g(λ) = <f, e_λ>. g is continuous and g = 0 means (P_V f)(0) = 0. As λ → ∞: with ψ = 1 - e^(-λτ), Z = <1,1>, L(λ) = ∫α e^(-λτ) = α(0)/λ + o(1/λ), the coefficient <ψ,1>/||ψ||² = 1 + α(0)/(2λZ) + o(1/λ), so e_λ = (coef) e^(-λτ) - α(0)/(2λZ) + o(1/λ) and g = (α(0)/λ)[f(0) - <f,1>/(2Z)] + o(1/λ) < 0. At the left end (λ → -∞ if T is finite, λ → -δ/2 if not) φ_λ/||φ_λ|| concentrates at the far end, its product with 1 tends to 0, e_λ → 1 and g → <f,1> > 0. So g has a zero, with a change of sign. g is real analytic in λ (an integral of exponentials against α) and not identically zero, so its zeros are isolated and at one of them, λ*, it changes sign. At a zero B = Π_λ f, and <f,1> = <f, Π_λ 1> > 0 shows B ≠ 0. In the variables of 4.1, E4 = 0 is linear in the coefficient β of B with nonzero factor ||φ_λ||², and on E4 = 0 one has E3' = <B - f, 1> = -<f, 1 - Π_λ 1> = -g(λ). So the (E4, E3) block of F(·,0) has degree ±1 on a small box around (λ*, β*). E1 and E2 are then solved for m and μ with nonzero derivatives (4.1). Hence F(·,0) has nonzero degree on a closed box isolating x*; F(·,ε) → F(·,0) uniformly on that box, so F(x,ε) = 0 has a solution in it for small ε, even if the zero of g is not simple. ∎

(b) B = f solves (L) trivially. For nondegeneracy take f_k = 1 - e^(-λ_k τ) (H is equivariant under f → Cf). Let δB be in the kernel: δB' = QδB + δc + δQ B, δB(0) = 0, and <δB_k, V> = 0 (the residual is zero, so only δB remains in DH). With Q = -diag(λ) the solution is δB_k = x0 + Σ x_j e^(-λ_j τ) + y τ e^(-λ_k τ), y = -δQ_kk. Orthogonality to V gives δB_k = y(τe^(-λ_k τ) - Π(τ e^(-λ_k τ))), and δB_k(0) = 0 gives y Π(τ e^(-λ_k τ))(0) = 0. Let K0 in V represent evaluation at 0 (<g,K0> = g(0) on V), λ_0 = 0, F(s) = α0∫e^(-sτ)K0. F is rational with denominator Π(s+λ_i), numerator of degree ≤ K, and F(δ+λ_i) = 1 for i = 0..K (the integrals converge because δ + λ_i + λ_j > 0), so

    F(s) = 1 - Π_{i=0}^K (s - δ - λ_i)/(s + λ_i).

Then Π(τe^(-λ_kτ))(0) = -F'(δ+λ_k) = Π_{i≠k}(λ_k - λ_i)/(δ+λ_k+λ_i) / (δ+2λ_k) ≠ 0. So y = 0, δB = 0, and then δc + δQ B = 0, so δc = 0 and δQ = 0. ∎

### 4.5 Theorem 5

From VV (38) the change of C is u = ∫0^τ v with v = λ'A and ∫(Δθ0 - α u)A = S^-1 λ/a. Write y0 = ε λ_r, so v = y0 u_a + λ_d'A_d with u_a = A_r/ε. Testing gives <h - u, u_a> = ε(R_00 y0 + ε R_0d λ_d) and <h - u, A_j> = ε²(R_j0 y0 + ε R_jd λ_d), where <h,w> means ∫w Δθ0 (finite, the support being compact when T is infinite). The system for (y0, λ_d) is a small perturbation of <∫w_i - h, w_k> in the basis (u*, B) of V.

 That limit matrix is invertible. Let U = ∫v, v in V, with <U,w> = 0 for all w in V. Take α right-continuous; when T is infinite U and v are exponential polynomials with rates below δ/2, so α(R)|U(R)v(R)| → 0 and the Stieltjes integrations by parts below have no term at infinity. Taking w = v: 0 = <U,U'> = α(T-)U(T)²/2 + ∫U²(-dα)/2 (no far term when T is infinite, by the growth condition). So U = 0 on the support of -dα, the drop at T included. V is closed under differentiation (B' = c + QB), so w = v' is allowed, and integrating by parts, 0 = <U,v'> = α(T-)U(T)v(T) - ∫Uv dα - ∫α v² = -||v||². So v = 0. This covers constant and step α. The boundary layer disappears uniformly in u = ∫v. ∎

Proof of Proposition 10. u = ∫v with <u,w> = ∫w Δθ0 for w in V. With w = 1 the right side is positive, so v ≠ 0. u is a nonzero exponential polynomial (real analytic), so its zeros are isolated. Convergence along Theorem 1 is Theorem 5. ∎

### 4.6 Theorem 6

Theorem 1 plus certificate A1: a Krawczyk test in C² encloses a unique zero of F(u,v) with nonsingular derivative; the swapped conjugate of the enclosure lies in the uniqueness box (now tested), so uniqueness gives v = conj u; the Lemma gives nondegeneracy; the values of B at the listed maturities are enclosed, and B_s > 0, B_l > 0 and the ratio inequality are checked on the enclosures. Then A_s(τ)/A_s(τ*) < A_l(τ)/A_l(τ*) is false for τ above τ*, and the strict inequalities persist for large a by the uniform convergence. ∎

### 4.7 Theorem 7

(a) B' = c + QB, B(0) = 0, so `L[B] (s) = (sI - Q)^-1 c / s` for s > s0, that is N_k(s)/(s det(sI - Q)) with N_k = c_k s + e_k, and det(sI - Q) = (s+u)(s+v) > 0. Then N_s(s)N_l(t) - N_l(s)N_s(t) = D(s-t), D = c_s e_l - e_s c_l. ∎
(b) Let u ≤ v be the exponents, φ_λ(τ) = ∫0^τ e^(-λx) dx (increasing, any real λ), and take the basis φ = φ_u and ψ of the space of B_s, B_l, where ψ = φ_v if u < v and ψ = χ = ∫0^τ x e^(-ux) dx = -∂φ_u/∂u if u = v. (If u = v and Q = -uI, then B_s and B_l are proportional, which independence excludes, so a Jordan block is what remains.) Write B_k = a_k φ + b_k ψ. Laplace transforms: L[φ_λ] = 1/(s(s+λ)), L[χ] = 1/(s(s+u)²). So N_k and D of (a) are
u < v: N_k = (a_k+b_k)s + (a_k v + b_k u), D = (v-u)(b_s a_l - a_s b_l);
u = v: N_k = a_k s + (a_k u + b_k), Π(s) = s(s+u)², D = a_s b_l - b_s a_l.
The ratio r = ψ/φ is monotone. For v > u, ∂ log φ_λ/∂λ = -E_λ[x], the mean of x under the density proportional to e^(-λx) on (0,τ), which increases with τ; so r = φ_v/φ_u is strictly decreasing. For u = v, r = χ/φ = E_u[x] is strictly increasing.
Let m = <f_l,1>/<f_s,1> > 0, g = f_l - m f_s and h = P_V g = B_l - m B_s. Then <h,1> = <g,1> = 0 and h(0) = 0, so with μ_w = <w,1> > 0, h = k(φ/μ_φ - ψ/μ_ψ). By the ratio hypothesis g is not zero and changes sign once, from negative to positive, and φ is strictly increasing, so <h,φ> = <g,φ> > 0. Under the probability measure proportional to αφ,
<h,φ> = k (E[φ]E[r] - E[φ r])/E[r].
By Chebyshev's inequality the bracket is positive when r decreases and negative when r increases. So k > 0 for u < v and k < 0 for u = v. Substituting a_l = m a_s + k/μ_φ and b_l = m b_s - k/μ_ψ gives a_s b_l - b_s a_l = -k(a_s μ_φ + b_s μ_ψ)/(μ_φ μ_ψ) = -k <f_s,1>/(μ_φ μ_ψ). Hence
u < v: D = (v-u) k <f_s,1>/(μ_φ μ_ψ) > 0;   u = v: D = -k <f_s,1>/(μ_φ μ_ψ) > 0. ∎

(c), (d): Theorem 1, the Lemma and certificates A2b, A2. In (d) the solution is exact by construction: the heights are the pairings of the other hat with the kernel K0 of V at 0, so (P_V f_k)(0) = 0. ∎

 Passage to finite a. For (c), (d) T is infinite and Re u, Re v > 0. In 4.1, Q_ε is near Q, so ||e^(Q_ε τ)|| ≤ C e^(-ρτ) with ρ > 0 uniformly for small ε, and the boundary layer forcing has integral O(ε). Hence A_d is bounded and converges to B uniformly on [0,∞), so the Laplace averages converge uniformly on compact sets of Re s > 0, with their derivatives. The antisymmetric difference A_s(s)A_l(t) - A_l(s)A_s(t), divided by s - t, therefore converges uniformly to D/(Π(s)Π(t)), including near s = t; this gives (d) on compact ranges and (c) at chosen s > t.

### 4.8 Theorem 8

(a) Section 6, Lemmas 1 to 3 (now from one rational function, without Cauchy determinants), with α0 by scaling: (Πh)(0) does not depend on α0 and ||τ - Πτ|| scales with sqrt(α0).
(b) From (a), since ||h - Π_K h|| → 0. ∎
(c) Section 6, Lemma 5, stated there for C¹; it holds verbatim for locally absolutely continuous h, since the product in the integration by parts is then absolutely continuous with integrable derivative. The counterexample without density: by Müntz's theorem Σ 4^(-j) < ∞ leaves infinitely many powers e^(-μτ) outside the closure, so adding the one function τ cannot give all of L²(α). A smooth compactly supported h outside that closed space has h(0) = 0, and every u_K lies inside it. ∎
(d) Section 6, Lemma 4. ∎
(e) α0 = 1. For general α0 the reproducing kernel, hence Πh, p and u for the point shock, are divided by α0. With α0 = 1: from (a), u = Πh + p(τ - Πτ) with p = (Πh)(0)/(Πτ)(0) = (-1)^K δ K(0,τ1)/P, K the reproducing kernel of V in L²(α). In x = e^(-cτ) the measure is x^b dx/c, V is the polynomials of degree ≤ K, K(0,τ1) = c k_K(1,x1) and k_K(1,x) = (K+b+1)P_K^(1,b)(2x-1) (Christoffel-Darboux). With δ/P = c(b+1)_(K+1)/K! this is the formula, and u(τ)/τ → p. By Darboux (Szegő 8.21.8), P_K^(1,b)(cos φ) = K^(-1/2) g(φ) cos((K + (b+2)/2)φ - 3π/4) + O(K^(-3/2)) with g ≠ 0; the cosine cannot tend to 0 for φ in (0,π). So |p_K| has order K^(b+3/2) along a subsequence. At x1: u = c k_K(x1,x1) + (p/c)(P_K ln - ln)(x1), where P_K projects on polynomials in x. c k_K(x1,x1) = O(K). With p_n = P_n^(0,b)(2x-1) and g_n = n!/(b+1)_(n+1), ∫x^b ln x p_n dx = (-1)^(n-1) (n-1)!/(b+1)_(n+1) for n ≥ 1; integrate by parts n times (no boundary terms since b > -1), use D^n ln x = (-1)^(n-1) (n-1)!/x^n, and ∫x^b (1-x)^n = n!/(b+1)_(n+1)]. So (ln - P_K ln)(x1) = Σ_{n>K} (-1)^(n-1) (g_n + g_(n-1)) p_n(x1), terms of size n^(-b-3/2). For b > -1/2 the series converges absolutely and uniformly on compact subsets of (0,1), hence pointwise to ln x there (it converges to ln in L²), the tail is O(K^(-b-1/2)), and u(τ1) = O(K). ∎

(f) Here <u_K,w> = w(τ1) for w in V_K. So <u_K,φ> = <u_K, φ - Πφ> + (Πφ)(τ1). In x = e^(-cτ) the measure is x^b dx/c, φ is a function g in C_c^∞(0,1), and p_n = P_n^(0,b)(2x-1) are orthogonal with ∫x^b p_n² = 1/(2n+b+1). They are eigenfunctions, with eigenvalue -n(n+b+1), of L = x(1-x)d²/dx² + ((b+1) - (b+2)x)d/dx, which is symmetric in x^b dx. Hence ∫x^b g p_n = ∫x^b (L^m g) p_n / (-n(n+b+1))^m for every m, so ||g - Π_K g|| decays faster than any power of K. Also |p_n(x1)| grows at most polynomially (Szegő 7.32), so Π_K g(x1) → g(x1). Finally ||u_K|| grows at most polynomially: by 8(a), ||u_K|| ≤ ||Πh|| + sqrt(α0/δ)|(Πh)(0)| with ||Πh||² = K(τ1,τ1) and |(Πh)(0)|² ≤ K(0,0)K(τ1,τ1), both polynomial in K (K(0,0) = Σ(δ+2λ_i) = O(K²) by Lemma 4). So <u_K, φ - Πφ> → 0 and <u_K,φ> → φ(τ1). ∎

### 4.9 Proposition 9

(a) Certificate A4: Krawczyk on G(M) - M = 0 (9 unknowns). The integrals are rational in M: with α0 = 1, a1 = ∫αA = (M+δI)^(-1)E/δ, and J = ∫α A A^T solves the Lyapunov equation (M+δI)J + J M^T = E a1^T + a1 E^T (the equation in VV's Lemma A.1 approach is for the Laplace transforms of A; the Θ integrals are derivatives of those). Routh-Hurwitz for Re spec M > -δ/2, disjoint boxes. (b) Certificate A3 (heights are 3×3 minors of the kernel pairings, so the three solutions are exact; g' ≠ 0), then Theorem 1 and the Lemma. ∎

## 5. Not proved

- Whether every sequence of equilibria has strongly convergent loadings. Theorem 2 bounds them; fast oscillation is not excluded. CONJECTURE: they are precompact.
- Existence for (L) for general shapes and K ≥ 2.
- Which limit solution the branch from a = 0 reaches, in general. CONJECTURE: the cross-multiplied Appendix E ordering holds in RDG's family and in gamma-shaped families with increasing θ_l/θ_s, also with complex exponents. Evidence (NUMERICS): about 5,500 random cases in RDG's family (ratio monotone wherever both averages are positive) and 4,300 gamma-shaped cases (no wrong sign of D). A proof for complex exponents needs more than the monotone likelihood ratio order used in 7(b), by 7(d); whether a strictly positive increasing ratio is enough is open.
- A reversal of the ranking in Appendix E inside their own family was not found.
- Pointwise (not mean-square) localization of smooth shocks as K grows: the long-end slope p tends to 0 only if (Πh)(0) decays fast (for λ_j = jc, smooth compactly supported h). Not written out.
- Density of the self-consistent factor spaces for shapes outside Theorem 4(b).
- Weak convergence (8(f)) is shown for λ_j = jc only.
- Theorem 8 needs T = ∞ and exponential α.
- RDG's calibrated value of a was not compared with the values here; a is in units with S as stated.

## 6. Theorem 8(a), (d), (c) as statements in Hilbert space


Setting. δ > 0. H = L²((0,∞), e^(-δτ)dτ). λ_0 = 0 and λ_1..λ_K distinct positive reals, e_i(τ) = e^(-λ_i τ), V = span(e_0..e_K) (independent, so "value at 0" is well defined on V), Π the orthogonal projection on V, τ the identity function, P = Π_{i=1}^K λ_i/(δ+λ_i). For v in V let Iv(τ) = ∫0^τ v. For h in H let g = Πh.

8(a). There is exactly one v in V with <Iv - h, w> = 0 for all w in V. With u = Iv and r = τ - Πτ: u = g + (g(0)/(Πτ)(0)) r, (Πτ)(0) = (-1)^K P/δ, ||r||² = P²/δ³, hence ||u - g|| = |g(0)|/sqrt(δ). Write Th = u; T is a bounded linear map of H.
8(d). Take for each K such a set of K rates. There is h in H with sup_K ||T_K h|| = ∞.
8(c). If h is C¹ with h, h' in H and h(0) = 0, then ||Th - h|| ≤ (8/δ)||h' - v*|| for all v* in V. If the V_K increase with dense union, then for every C¹ h with h, h' in H, ||T_K h - h|| → |h(0)|/sqrt(δ).

Lemma 1 (one rational function). Let c_i be the coefficients of Πτ, r = τ - Σ c_i e_i, and for s > 0, Φ(s) = ∫r e^(-sτ) dτ = 1/s² - Σ c_i/(s+λ_i). Then Φ(s) = N(s)/(s² Π_{i≥1}(s+λ_i)) with N a polynomial of degree ≤ K+1. Orthogonality r ⊥ V says Φ(δ+λ_j) = 0 for j = 0..K, so N = κ Π_{j=0}^K (s - δ - λ_j). Evaluating N(0) = Π_{i≥1}λ_i gives κ = (-1)^(K+1) P/δ. ∎

Lemma 2. r(0) = -Σ c_i = lim sΦ(s) as s → ∞ = κ, so (Πτ)(0) = -κ = (-1)^K P/δ ≠ 0. And ||r||² = <r,τ> = ∫rτ e^(-δτ) = -Φ'(δ); only the factor s - δ vanishes at δ, so Φ'(δ) = κ Π_{i≥1}(-λ_i)/(δ² Π_{i≥1}(δ+λ_i)) = -P²/δ³. ∎

Lemma 3 (8(a)). The set IV equals {w in V : w(0) = 0} + Rτ, by integrating the e_i. Put p = g(0)/(Πτ)(0) and u = g + pr = (g - pΠτ) + pτ. The bracket is in V and vanishes at 0, so u is in IV; and <u - h,w> = <g - h,w> + p<r,w> = 0 for w in V. Uniqueness: if u = w0 + aτ, w0 in V, w0(0) = 0, is orthogonal to V, then 0 = Πu = w0 + aΠτ; at 0 this gives a = 0; then w0 = 0. Finally ||u - g|| = |p| ||r||. Boundedness of T: g and g(0) depend linearly and continuously on h. ∎

Lemma 4 (8(d)). Let K0 in V with <K0,w> = w(0) on V, and F(s) = ∫K0 e^(-sτ) dτ = Σ k_i/(s+λ_i), so F(δ+λ_j) = <K0,e_j> = 1 for j = 0..K. 1 - F has denominator Π_{i=0}^K (s+λ_i) and a monic numerator of degree K+1 with these roots, so 1 - F = Π_{i=0}^K (s-δ-λ_i)/(s+λ_i). Comparing lim sF(s): K0(0) = Σ k_i = Σ_{i=0}^K (δ+2λ_i) ≥ (K+1)δ. Now ||K0||² = K0(0), ΠK0 = K0, and ||T K0|| ≥ K0(0)/sqrt(δ) - ||K0||, so ||T|| ≥ sqrt(K0(0)/δ) - 1 → ∞. Banach-Steinhaus. ∎

Lemma 5 (8(c)). For C¹ f, g with f, f', g, g' in H and f(0)g(0) = 0: <f,g'> = <δf - f', g> (integrate (f g e^(-δτ))'; the product is integrable with integrable derivative, so it tends to 0). With f = g and g(0) = 0: δ||g||²/2 = <g,g'>, so ||g|| ≤ (2/δ)||g'||. Let u* = Iv*, e = Th - u* (in IV, e(0) = 0), f = h - u*. Since e' is in V: <Th,e'> = <h,e'>, so δ||e||²/2 = <e,e'> = <f,e'> = <δf - f', e> ≤ (δ||f|| + ||f'||)||e|| ≤ 3||f'|| ||e||, using f(0) = 0 and f' = h' - v*. So ||e|| ≤ (6/δ)||f'|| and ||Th - h|| ≤ ||e|| + ||f|| ≤ (8/δ)||f'||. With density take v*_K → h', which gives the limit 0 when h(0) = 0. In general h = (h - h(0)) + h(0), and the constant is in V, so by 8(a) ||T h(0) - h(0)|| = |h(0)|/sqrt(δ); combine with the triangle inequality. ∎

