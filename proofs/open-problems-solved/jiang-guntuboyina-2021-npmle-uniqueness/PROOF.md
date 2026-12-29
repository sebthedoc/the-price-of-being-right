# Is the NPMLE unique when the design has full column rank? Proofs

Source of the question: H. Jiang and A. Guntuboyina, arXiv 2108.09816v2, p. 4 and section 5.2.

## Statements

(a) For every p >= 2 there is a design with p+1 rows, any p of them linearly independent, and responses all equal to one level c, with more than one NPMLE. (Also in Lean: MIXGEN.lean.)

(b) Theorem A. Let K = R^p, all rows nonzero and the design of full column rank p. If the rows split into two groups with spans meeting only in 0, each group with more rows than its rank, then there is a non-empty open set of responses with infinitely many NPMLEs. (On paper only.)

(c) Theorem B. Let K = R^p, all rows nonzero and the design of full column rank p. Let the rows that are multiples of one vector w form a group I, and let w together with the remaining rows be linearly independent. Then the NPMLE is unique for almost every y. The method, and the case K0 = R of the lemma below, are due to Haiyang Wang, "Almost-sure uniqueness of the Gaussian location NPMLE", arXiv 2609.23903 (Theorem A.1), an unrefereed manuscript. The case p = 1 is not new. (On paper only.)


##### Setting

Noise variance 1 (otherwise divide y and β by σ). Data y in R^n, rows x_i in R^p, φ the standard normal density. For a probability G on K put f_i(G) = ∫ φ(y_i - x_i·β) dG(β). An NPMLE maximises Σ log f_i(G). K = R^p unless stated. Facts used, from the source: an NPMLE exists (Theorem 1); the fitted vector (f_i) is the same for all NPMLEs (Theorem 1); G is an NPMLE if and only if D(b) = Σ_i φ(y_i - x_i·b)/f_i(G) ≤ n for all b in K (Proposition 2). Since ∫ D dG = n, an NPMLE is carried by {D = n}.

##### (a)

Let n = p+1 and u_1, ..., u_n unit vectors at the vertices of a regular simplex centred at 0. Then Σ u_i = 0, u_i·u_j = -1/p for i ≠ j, Σ u_i u_i⊤ = (n/p) I, and any p of them are independent. For p = 2 the angles are 0, 120 and 240 degrees. Take y = (c, ..., c) and F_c(b) = Σ exp(-(c - u_i·b)²/2).

1. For c in [0,1] the maximum of F_c is attained and all maximisers lie in one bounded set. The b solving u_i·b = c for i ≤ p gives F_c ≥ p. Take b_k with |b_k| → ∞ and c_k in [0,1], and pass to a subsequence along which every u_i·b_k converges in [-∞, ∞]. At most p-1 limits are finite, since p independent rows would bound b_k. So limsup F_{c_k}(b_k) ≤ p-1. Hence there is one closed ball B containing all maximisers for all c in [0,1]. The function (c,b) → F_c(b) is continuous on [0,1] × R^p, and M(c) = max over b in B of F_c(b) is therefore continuous in c.
2. Let A be the set of c in [0,1] with F_c(0) = M(c). A is closed, since F_c(0) and M(c) are continuous in c. 0 lies in A, and for c = 0 the point 0 is the only maximiser.
3. 1 does not lie in A. Take b = -t u_1 and s_i = u_i·b, so s_1 = -t and s_i = t/p otherwise. Then exp(s - s²/2) = 1 + s - s³/3 + O(s⁴), Σ s_i = 0 and Σ s_i³ = -t³(1 - 1/p²). Hence F_1(b) = e^(-1/2) (n + t³(1 - 1/p²)/3 + O(t⁴)) > F_1(0) for small t > 0.
4. Let c* be the supremum of the c with [0,c] contained in A. Then c* lies in A because A is closed, c* < 1 because 1 does not lie in A, and there are c_k decreasing to c*, not in A, with maximisers b_k ≠ 0 in B. A subsequence tends to some b*. By joint continuity F_{c*}(b*) = lim F_{c_k}(b_k) = lim M(c_k) = M(c*), so b* maximises F_{c*}. The gradient of F_c at 0 is c e^(-c²/2) Σ u_i = 0 and the Hessian is (c² - 1) e^(-c²/2) (n/p) I, negative definite at c = c*. The Hessian of F_c at b is continuous in (c,b) jointly, so it is negative definite for all c near c* and all b in one small ball around 0. So 0 is the only maximiser in that ball, b_k lies outside it, and b* ≠ 0.
5. Let c = c* and M = F_c(0) = F_c(b*). The point mass G1 at 0 has f_i = φ(c), and D(b) = F_c(b) e^(c²/2) ≤ M e^(c²/2) = n, so G1 is an NPMLE. For a permutation π of the vertices let R_π be the orthogonal map with R_π u_i = u_{π(i)}, and let G2 be the average over π of the point masses at R_π b*. Its fitted values are f_i = (1/n) Σ_k φ(c - u_k·b*) = M/(n √(2π)) = φ(c). So G2 is an NPMLE, and G2 ≠ G1 since b* ≠ 0. Every mixture of G1 and G2 is an NPMLE too.

Compact K: the same holds for every closed K containing 0 and all the points R_π b*.

##### (b)

Let the rows, all nonzero and of full column rank p, be split into I and J with span(I) ∩ span(J) = 0, |I| > r = rank(I) and |J| > rank(J). Full column rank means that the rows span R^p, so R^p is the direct sum of span(I) and span(J). Take a basis a_1, ..., a_r of span(I) and a basis a_(r+1), ..., a_p of span(J). Then (s,t), with s = (a_1·β, ..., a_r·β) and t = (a_(r+1)·β, ..., a_p·β), are linear coordinates of β, and x_i·β = ξ_i·s for i in I, x_j·β = η_j·t for j in J, where ξ_i and η_j are the coefficients of the rows in these bases. The likelihood is L_I(law of s) · L_J(law of t).

Block I. Choose v outside the range of the matrix with rows ξ_i (possible since |I| > r), and put y_I = τv. The best point mass is at the least squares point b, with residuals r_i = y_i - ξ_i·b, not all zero. Take i with r_i ≠ 0, extend ξ_i to a basis B of rows, and let b' solve ξ_j·b' = y_j for j in B. For G the point mass at b,
D(b') = Σ_{j in I} exp(-((y_j - ξ_j·b')² - r_j²)/2) ≥ exp(r_i²/2) > |I|
for τ large. So this G is not optimal, hence no point mass is. The strict inequality persists for y_I near τv. The same holds for J.

On the resulting open set take block NPMLEs G_I and G_J. Neither is a point mass. Every law of (s,t) with these two marginals maximises both factors, hence the likelihood. Two probabilities that are not point masses have infinitely many couplings.

Compact K: the argument holds for K = K_I × K_J in the coordinates (s,t), with compact factors that contain the points b and b' of their block, taken at y = τv, in their interiors. Both points depend linearly on the responses of the block, so they stay in the factor for responses near τv. A point on the boundary would not suffice. A ball is not of this product form.

Example. Rows (1,0), (-1,0), (0,1), (0,-1). Here s = β_1 has observations y_1 and -y_2, and t = β_2 has y_3 and -y_4. A block of two observations at distance d has a point mass as NPMLE exactly when d ≤ 2: at the midpoint D(u) = 2 exp(-u²/2) cosh(ud/2). So there are infinitely many NPMLEs whenever |y_1+y_2| > 2 and |y_3+y_4| > 2.

##### (c)

Statement. Let X have full column rank and nonzero rows. Let the rows that are multiples of a vector w form a group I, and let w together with the other rows x_j, j in J, be linearly independent. Then the NPMLE is unique for almost every y. If all rows are independent, it is unique for every y.

Lemma (for K0 = R this is Wang's Theorem A.1 in dimension 1, after a change of variables). Let m ≥ 1, a_i ≠ 0 for i = 1..m, K0 = R or a non-empty compact set, and f_i(G) = ∫ φ(y_i - a_i t) dG(t) with G on K0. For almost every y the maximiser of Σ log f_i is unique.

Proof. Let V(y) be the maximal value. V(y) + |y|²/2 + (m/2) log 2π is the supremum over G of Σ_i log ∫ exp(y_i a_i t - a_i² t²/2) dG(t). For each G each integral is positive and at most exp(y_i²/2), and its logarithm is convex in y_i by Hölder's inequality. So the supremum is convex and finite. Hence V is differentiable almost everywhere. Take such a y. For any maximiser G, V(y') - Σ log f_i(G, y') is non-negative and vanishes at y' = y, so ∂V/∂y_i = -∫ (y_i - a_i t) φ(y_i - a_i t) dG / f_i. Differentiation under the integral is allowed by dominated convergence, since |z φ(z)| ≤ (2πe)^(-1/2) for all z. Thus the right side is the same for all maximisers. Maximisers are carried by {D = m}, which is finite: D is analytic, tends to 0 at infinity and is not constant. Suppose two maximisers differ. Let t_1, ..., t_N be the union of their supports, u and v their weights, Φ_ij = φ(y_i - a_i t_j). Then Φ(u - v) = 0. Choose a nonzero h in the kernel of Φ with inclusion-minimal support T. Since D(t_j) = m for all j, Σ_j h_j = Σ_i (Φh)_i/(m f_i) = 0. So the weights (u+v)/2 ± εh are maximisers for small ε. Applying the derivative identity to both gives Σ_j h_j Φ_ij (y_i - a_i t_j) = 0, hence Σ_j h_j t_j Φ_ij = 0 because a_i ≠ 0. So (h_j t_j) is in the kernel, with support in T. By minimality the kernel vectors supported in T form a line, so h_j t_j = λ h_j and t_j = λ on T. But |T| ≥ 2, since Φ has positive entries. Contradiction.

Proof of the statement. The numbers t0 = w·β and t_j = x_j·β, j in J, are free linear coordinates of β. Each j in J contributes at most φ(0), with equality if and only if t_j = y_j almost surely. The rows in I, x_i = a_i w, contribute a likelihood that depends on the law of t0 only. All bounds are attained together, so every NPMLE has t_j = y_j and an optimal law of t0, which is unique by the lemma for almost every y_I. If all rows are independent, β is the solution of Xβ = y. 

Compact K: here compact K means a coordinate box, a product of closed bounded intervals in the coordinates (t0, t_J), not a ball. Then t_j is the point of its interval closest to y_j, which is unique, and the lemma applies to t0 on its interval.

