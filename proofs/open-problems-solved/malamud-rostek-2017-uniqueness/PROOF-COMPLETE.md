# Malamud-Rostek (2017), equation (15): all price impacts

Order: setting; Theorem 0, A, B and the uniqueness corollary, which are what Lean checks in [Main.lean](Main.lean); then Theorem C (existence), Theorem P (perturbation limit) and Theorem N (what fails if zero-cost round trips are admitted), which are on paper only, not in Lean. Checked by a second AI reviewer; not refereed.

## Setting

Finitely many traders i and places p = (exchange, asset); N(i) is the set of places of trader i. Every place lies in N(i) for at least three traders. Sigma (asset covariance) is positive definite, C_i maps a place in N(i) to its asset (C_i^T y nets y by asset), V_i = C_i Sigma C_i^T, a_i > 0. So V_i y = 0 iff y nets to zero in every asset (a round trip). E_i pads a vector on N(i) with zeros, z_i restricts z to N(i). M^+ is the Moore-Penrose inverse. PSD / PD = positive semidefinite / definite.

Solution: PSD Lambda_i with Lambda_i = (S_{-i}^+)_{N(i)} for all i, where M_j = a_j V_j + Lambda_j, X_j = M_j^+, S_{-i} = sum_{j != i} E_j X_j E_j^T.

## Theorem 0 (at most one PD solution; `global_uniqueness_singular_V` in Lean)

Here V_i is any PSD matrix. M_j, X_j, S_{-i} are then PD (every place has two traders besides i). Let Lambda, Lambda' be PD solutions and t >= 1 the least number with Lambda_j <= t Lambda'_j and Lambda'_j <= t Lambda_j for all j. Suppose t > 1. Name the solutions so that w.Lambda_i w = t w.Lambda'_i w for some i, w != 0.

Step 1. For any such pair (i, w) put u = S_{-i}^{-1} E_i w and q_j = X_j u_j (j != i). Since M_j <= t M'_j we have X_j >= X'_j / t, hence S_{-i}^{-1} <= t S'^{-1}_{-i}. The quadratic forms of both sides on E_i w are w.Lambda_i w <= t w.Lambda'_i w, which are equal. So (t S'^{-1}_{-i} - S_{-i}^{-1}) E_i w = 0, so (S_{-i} - S'_{-i}/t) u = 0, so each term u_j.(X_j - X'_j/t) u_j vanishes, q_j = X'_j u_j / t, and M_j q_j = u_j = t M'_j q_j. That is (Lambda_j - t Lambda'_j) q_j = (t-1) a_j V_j q_j. Pairing with q_j, the left is <= 0 and the right >= 0. So V_j q_j = 0 and Lambda_j q_j = t Lambda'_j q_j.

Let W_j = {w : V_j w = 0, Lambda_j w = t Lambda'_j w}. Then q_j in W_j and sum_{j != i} E_j q_j = S_{-i} u = E_i w != 0, so U = sum_j E_j W_j is not zero.

Step 2. For any i and w in W_i, Step 1 applies. u_i = Lambda_i w by (15), and M_i w = Lambda_i w, so X_i u_i = w. With S = sum_all E_j X_j E_j^T this gives S u = 2 E_i w, and X_j u_j in W_j for every j including i.

Step 3. Let d = dim U and P = S^{-1} U. P is spanned by the u of Step 2. Let r_j = dim {z_j : z in P}. X_j maps this space one to one into W_j (Step 2) and onto it (take i = j). So dim W_j = r_j. The map z -> E_j X_j (S^{-1} z)_j sends U into E_j W_j, a subspace of U, and is multiplication by 1/2 there. Its trace is r_j / 2. These maps sum to the identity of U, so d = sum r_j / 2. Some d coordinates determine a vector of P and take all values; each lies in N(j) for three traders j. So sum r_j >= 3d. Hence 2d >= 3d with d > 0. Contradiction. So t = 1.

## Theorem A (zero price impact is fixed by who trades where)

Call places equivalent if exactly the same traders trade them (atoms). T = {z : on each atom, z nets to zero asset by asset}. For every solution put K_i = ker M_i = {y : V_i y = 0, Lambda_i y = 0} (both terms are PSD). Then ker S_{-i} = T and K_i = {z_i : z in T supported in N(i)}.

Proof. Z = {z : z_j in K_j for all j}.
(a) y in K_i implies E_i y in Z: y.Lambda_i y = (E_i y).S_{-i}^+ (E_i y) = 0, S_{-i}^+ is PSD with the kernel of S_{-i}, so E_i y in ker S_{-i}. As ker X_j = ker M_j, this says (E_i y)_j in K_j for j != i. And (E_i y)_i = y.
(b) So z in Z implies E_j z_j in Z. Thus Z is closed under restriction to N(j) and to its complement, hence to every atom c (an intersection of such sets). For a trader j of c, the piece z_c lies in K_j, so it nets to zero. Hence Z is the orthogonal sum of spaces Q_c of round trips on atoms; Z is inside T.
(c) ker S_{-i} = {z : z_j in K_j, j != i} = Z: by (a) each E_j z_j (j != i) lies in Z, and every atom has a trader j != i, so every atom piece of z lies in Z. Also K_j = vectors of Z supported in N(j), by (a) and the definition of Z.
(d) It remains to show that every round trip y on an atom c lies in Q_c. Let y' be y minus its projection on Q_c; it is a round trip on c orthogonal to Z. Take two traders i != k of c and S = S_{-i}, PD on the orthogonal complement Z' of Z = ker S.
y'.Lambda_i y' = y'.S^+ y' = max_{z in Z'} [2 y'.z - z.S z] <= max_{z in Z'} [2 y'.z_k - z_k.X_k z_k] <= y'.M_k y' = y'.Lambda_k y'.
Here y' is supported in N(k), z_k is orthogonal to K_k (since E_k K_k is in Z), y' lies in range M_k = K_k^perp, and V_k y' = 0. The ordered pair (i,k) was arbitrary, so also y'.Lambda_k y' <= y'.Lambda_i y'. Hence all are equalities. The maximiser z (it exists, S being PD on Z') then satisfies z_k = M_k y' (unique maximiser of the last expression on range M_k) and z_j.X_j z_j = 0 for every j != i, k. So z_j is in K_j and also orthogonal to K_j: z_j = 0. If y' != 0 then M_k y' != 0, so z is non-zero at some place p of N(k). A third trader j of p has z_j != 0. Contradiction. So y' = 0. QED

## Theorem B (reduction to the merged market)

Merge the places of each (atom, asset) pair. B is the 0/1 matrix (place, merged place), V_i = B_i V*_i B_i^T. The merged market has PSD V*_i, three traders per place, and N*(i) the merged places of trader i. The solutions of (15) are exactly Lambda_i = B_i L_i B_i^T with L a PD solution of the merged market.

Proof. T is the orthogonal complement of range B. Necessity: by Theorem A, Lambda_i vanishes on the part of T inside N(i), so Lambda_i = B_i L_i B_i^T with L_i symmetric. L_i is PD: a non-zero y = B_i m has E_i y orthogonal to T = ker S_{-i}, hence y.Lambda_i y = (E_i y).S_{-i}^+ (E_i y) > 0.
Both directions: let L_i be PD (or merely such that N_j = a_j V*_j + L_j is PD). Write B = U D with D = diag(sqrt(block sizes)) and U with orthonormal columns. Then M_j = U_j D_j N_j D_j U_j^T, X_j = U_j D_j^{-1} N_j^{-1} D_j^{-1} U_j^T, S_{-i} = U D^{-1} S*_{-i} D^{-1} U^T with S*_{-i} = sum E*_j N_j^{-1} E*_j^T PD, and S_{-i}^+ = U D S*^{-1}_{-i} D U^T = B S*^{-1}_{-i} B^T. Restricting to N(i), (15) reads B_i L_i B_i^T = B_i (S*^{-1}_{-i})_{N*(i)} B_i^T, and B_i has full column rank. QED

## Corollary (uniqueness)

In every market (15) has at most one solution. (Theorem B, then Theorem 0 for the merged market.)

## Theorem C (existence)

Paper only, not in Lean.

In the merged market (stars dropped) let W_i = ker V_i. Condition (R): for all subspaces Y_i of W_i, not all zero, sum_i dim Y_i < 2 dim(sum_i E_i Y_i). A solution exists iff (R) holds.

Necessity. Let L be a PD solution, H = {i : Y_i != 0}, U = sum E_i Y_i, G_i = Y_i^T L_i Y_i (Y_i a basis matrix), F_i = E_i Y_i G_i^{-1/2} for i in H. As V_i Y_i = 0, G_i = Y_i^T M_i Y_i, so X_i >= Y_i G_i^{-1} Y_i^T. Hence T_i = sum_{j in H, j != i} F_j F_j^T <= S_{-i}. Put S_H = T_i + F_i F_i^T (range U) and Q = S_{-i} + F_i F_i^T >= S_H. By (15) F_i^T S_{-i}^{-1} F_i = I, so F_i^T Q^{-1} F_i = I/2, and therefore F_i^T S_H^+ F_i >= I/2. The traces of F_i^T S_H^+ F_i sum to rank S_H = dim U. So sum dim Y_i <= 2 dim U.
Suppose equality. Then F_i^T S_H^+ F_i = F_i^T Q^{-1} F_i, so for y = F_i b: (Q - S_H) Q^{-1} y = 0. With u = S_{-i}^{-1} y one has Q^{-1} y = u/2, so (S_{-i} - T_i) u = 0. Therefore u_j = 0 for j outside H and X_j u_j in range Y_j for j in H, j != i. Also u_i = L_i Y_i G_i^{-1/2} b and M_i Y_i = L_i Y_i give X_i u_i = Y_i G_i^{-1/2} b, and S u = 2y, S summing over all traders. So P = S^{-1} U is spanned by these u, X_j maps {u_j} one to one into range Y_j and (i = j) onto it, and dim {u_j} = dim Y_j. Step 3 of Theorem 0, coordinate count, gives sum dim Y_j >= 3 dim U, against sum dim Y_j = 2 dim U > 0. QED

Potential. D = {X = (X_i) : X_i PD, a_i V_i^{1/2} X_i V_i^{1/2} < 2I}, S(X) = sum E_i X_i E_i^T,
Psi(X) = log det S(X) - (1/2) sum_i [log det X_i + log det(2I - a_i V_i X_i)].

(i) Stationary points of Psi are the solutions, L_i = X_i^{-1} - a_i V_i. With M = X_i^{-1} and L = M - a_i V_i, the gradient condition is E_i^T S^{-1} E_i = (2I - a_i V_i X_i)^{-1}(X_i^{-1} - a_i V_i) = M (M+L)^{-1} L, where M + L = 2M - a_i V_i is PD on D. With P = E_i^T S_{-i}^{-1} E_i (PD), Woodbury gives E_i^T S^{-1} E_i = M (M+P)^{-1} P = M - M (M+P)^{-1} M. The map P -> M - M(M+P)^{-1}M is one to one, so L = P, which is (15) and PD. Conversely a solution gives X_i = M_i^{-1} in D, stationary.

(ii) D is geodesically convex and Psi is geodesically convex on it (metric of PD matrices). Along a geodesic X_i(t), det S is a positive sum of exponentials (Cauchy-Binet), and log det X_i is linear. For G(X) = a V^{1/2} X V^{1/2}/2 and A#B the geometric mean: G(X#Y) <= G(X)#G(Y) (Ando) and G#H + (I-G)#(I-H) <= I (joint concavity). So I - G(X#Y) >= (I - G(X))#(I - G(Y)) > 0, and det of the right side is the geometric mean of the determinants. Psi -> +infinity at the boundary points of D inside the PD cone. So Psi, set to +infinity outside D, is closed and geodesically convex.

(iii) Coercivity under (R). For such a function the sublevel sets are compact if Psi -> +infinity along every geodesic ray from one point x0 of D that stays in D (an unbounded sublevel set containing x0 would, by convexity and closedness, contain a whole limit ray; rays leaving D leave every sublevel set). Take x0 = (cI) with c small and X_i(t) = c exp(t H_i) in D for all t, H = (H_i) != 0, with orthonormal eigenvectors e_ia and eigenvalues k_ia. Staying in D forces e_ia in W_i when k_ia > 0, and then det(2I - a_i V_i X_i(t)) stays bounded away from 0 and infinity. Put F_s = span{E_i e_ia : k_ia >= s}, h_s = #{(i,a) : k_ia >= s}, N = sum |N(i)|. Cauchy-Binet and the greedy rule give log det S(X(t)) = t m + O(1), m = int_0^inf dim F_s ds - int_{-inf}^0 (n - dim F_s) ds, n the number of places. So the slope of Psi is
int_0^inf (dim F_s - h_s/2) ds + int_{-inf}^0 [(N - h_s)/2 - (n - dim F_s)] ds.
s > 0: the vectors involved are round trips, so (R) makes the integrand >= 0, and > 0 if h_s > 0. s <= 0: let c' = n - dim F_s. A z orthogonal to F_s has z_j in span{e_ja : k_ja < s}, so N - h_s >= sum_j dim{z_j : z in F_s^perp} >= 3c' (coordinate count). So the integrand is >= c'/2, and it is > 0 whenever N - h_s > 0. As H != 0, the slope is > 0. Hence Psi attains its minimum in D, which by (i) is a solution. QED

Reading (R). sum_i dim(U cap E_i W_i) - 2 dim U is supermodular in U, so it has a largest maximiser, which is invariant under rescaling the assets one by one; hence (R) may be checked asset by asset. One asset and dealers with two exchanges: (R) says that every set H of dealer edges has |H| < 2 rank(H), that is, no v >= 2 exchanges carry 2v - 2 or more dealers among them. So four exchanges with one dealer per pair (K4, any risk aversions, any variance, three traders per exchange) have no solution of (15), singular or not.

## Theorem P (perturbation limit)

Paper only, not in Lean.

(P0) For PD V_i there is exactly one solution Lambda(V); it is PD, increasing in V, and Lambda(tV) = t Lambda(V). Proof: F_V(Lambda)_i = (S_{-i}^{-1})_{N(i)} is increasing in Lambda and in V. Let n_p be the number of traders at p, g >= max a_j lambda_max(V_j) and D_i = diag_{p in N(i)} g/(n_p - 2). Then M_j <= diag g(n_p - 1)/(n_p - 2), so S_{-i} >= diag (n_p - 2)/g and F_V(D) <= D. The iterates from 0 increase, stay below D and converge to a PD solution. Uniqueness is Theorem 0. Monotonicity follows from the iterates; homogeneity from F_{tV}(t Lambda) = t F_V(Lambda).

(P1) Lambda0 = lim_{e -> 0} Lambda(V + eI) exists (decreasing, PSD).

(P2) Let V^k_i be PD, V^k_i -> V_i, and V^k_i >= (1 - d_k) V_i with d_k -> 0. Then Lambda(V^k) -> Lambda0. This covers every V + E_k with E_k PSD, E_k -> 0 and V + E_k PD, hence every perturbation V + eQ, Q PD. Proof: with e_k >= max |V^k_i - V_i|, e_k -> 0, V^k <= V + e_k I, so Lambda(V^k) <= Lambda(V + e_k I). With V^k_i >= m_k I > 0 and 0 < h < 1: V^k >= (1-h)(1-d_k) V + h m_k I, so by (P0) Lambda(V^k) >= (1-h)(1-d_k) Lambda(V + e' I) >= (1-h)(1-d_k) Lambda0, e' = h m_k/((1-h)(1-d_k)). Let h -> 0. QED

(P3) If (R) holds in the merged market, Lambda0 is the solution of (15). Proof: V_i + eI = B_i (V*_i + e D_i^{-2}) B_i^T + e (projection on the part of T in N(i)), D_i^2 = B_i^T B_i. So Lambda(V + eI) is the direct sum of B L^e B^T, with L^e the solution of the merged market for V*_i + e D_i^{-2}, and of e b_i I on T, atom by atom, where 1/b_i = sum_{j != i} 1/(a_j + b_j) over the traders of the atom (solvable by P0). Let Psi_e be the potential for V* + e D^{-2} and X* the minimiser of Psi_0 = Psi. Psi_e >= Psi on its domain, and Psi_e(X*) -> Psi(X*). The minimiser X_e of Psi_e has Psi(X_e) <= Psi_e(X_e) <= Psi_e(X*), so X_e stays in a compact sublevel set of Psi and every limit point minimises Psi. Hence X_e -> X* and L^e -> the merged solution. QED

(P4) Define the residual cost form of (15) for PSD M_j by y.F(Lambda)_i y = inf {sum_{j != i} q_j.M_j q_j : sum E_j q_j = E_i y} ("inverses as limits": a zero-cost order is absorbed freely). Call a PSD fixed point a generalised solution. Then Lambda0 is one, and it is the largest. Proof: at Lambda(V + eI), M_j decreases to its limit as e decreases, and two infima commute, so Lambda0 = F(Lambda0). If Lambda is any generalised solution, F_{V+eI}(Lambda) >= F_V(Lambda) = Lambda, so the iterates from Lambda increase, stay below D (take g large) and converge to Lambda(V + eI) >= Lambda. QED

## Theorem N (generalised solutions need not be unique)

Paper only, not in Lean.

One asset with variance 1, three exchanges, three dealers (one for each pair of exchanges), one further trader per exchange, all a = 1. (R) holds (3 < 4), so (15) has exactly one solution. A second generalised solution is Lambda_i = (1/4) J on N(i) (J all ones) for all six traders. Check: every M_j = (5/4) J on N(j), so round trips of the dealers cost nothing. Any two dealers connect all three exchanges, and so do all three. So for each i the other five absorb an order y at a cost depending only on the total s = 1.y, namely s^2 / (5 x 4/5) = s^2/4. Hence y.F_i y = (1.y)^2/4. QED

This second point is the ordinary single-exchange equilibrium of six traders. It is not a solution of (15) with Moore-Penrose inverses, and the dealers' demands are not functions of the two prices.
