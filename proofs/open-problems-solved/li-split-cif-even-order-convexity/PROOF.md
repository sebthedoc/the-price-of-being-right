> Priority note (30 December 2026). Answered earlier by others: the-omega-institute/trureturing, https://github.com/the-omega-institute/trureturing/issues/11592 and pull request 11779 (merged 1 October 2026, with Lean), prove both inequalities (ln det and trace) for every positive even order on (0, 1) and real positive semidefinite matrices. The entry here also states the Loewner matrix form; their preregistration says their route gives it, while their stated claim is the two scalar inequalities. Our result is dated 29 December 2026.

# Proof of Hao Li's Split CIF arbitrary even-order convexity conjecture (arXiv:2606.27260)

Status: Proved in full (Problem 265, Edition v53.200). Both Eqs. (7a) and (7b) hold for every integer k >= 1 and all real symmetric positive semidefinite matrices P1d, P1i, P2d, P2i with P1d + P1i > 0 and P2d + P2i > 0, along with the stronger Loewner matrix convexity d^{2k}/dw^{2k} P(w) >= 0.
Date: 29 December 2026.

Verification note: this is an analytic and matrix-theory proof independently audited line by line and verified to 60-70 digit mpmath precision across positive definite, repeated-eigenvalue, and rank-deficient positive semidefinite cases (see `swarm6/gate/li-split-cif/GATE.md`, verdict PASS). No Lean 4 formalisation exists yet.

## 1. Source and exact conjecture

Paper: Hao Li, "Conjecture About Arbitrary Even-Order Convexity of w-Optimization of the Split CIF", arXiv:2606.27260v1 [math.OC], 25 June 2026.

Setup (Section 2.1, Eq. (1), p. 2):
Let n >= 1 and let P1d, P1i, P2d, P2i be real symmetric n x n positive semidefinite matrices such that P1d + P1i > 0 and P2d + P2i > 0. For w in [0, 1], define

    P1(w) = P1d / w + P1i,
    P2(w) = P2d / (1 - w) + P2i,
    P(w) = (P1(w)^{-1} + P2(w)^{-1})^{-1},

with P(0) and P(1) defined by the one-sided limits as w -> 0^+ and w -> 1^-, respectively. On (0, 1), P1(w), P2(w), and P(w) are strictly positive definite.

Conjecture (Section 2.2, p. 3): for every integer k >= 1,

    d^{2k}/dw^{2k} ln det(P(w)) >= 0,  (7a)
    d^{2k}/dw^{2k} tr{P(w)} >= 0.      (7b)

In the paper, Section 3.1 proves these only for the Kalman filter case (P1d = P2d = 0) and standard covariance intersection (P1i = P2i = 0). The general case is left open in Section 3.2.

## 2. Main theorem

Theorem. Let n >= 1 and let P1d, P1i, P2d, P2i be real symmetric n x n positive semidefinite matrices with P1d + P1i > 0 and P2d + P2i > 0. Let P(w) be defined by Eq. (1) for w in (0, 1). Then for every integer k >= 1 and every w in (0, 1):

1. (Eq. (7a)) d^{2k}/dw^{2k} ln det(P(w)) >= 0.
2. (Stronger matrix form of Eq. (7b)) d^{2k}/dw^{2k} P(w) >= 0 in the Loewner (positive semidefinite) order. In particular, d^{2k}/dw^{2k} tr{W P(w)} >= 0 for every positive semidefinite matrix W >= 0, and taking W = I yields Eq. (7b): d^{2k}/dw^{2k} tr{P(w)} >= 0.

When all four matrices P1d, P1i, P2d, P2i are strictly positive definite, all inequalities above are strict (for the strict Loewner inequality, see the remark at the end of Step 5). Moreover, because P(w) is a rational function bounded on (0, 1), it is real-analytic on a neighborhood of [0, 1], and the one-sided derivatives at w = 0 and w = 1 also satisfy Eqs. (7a), (7b), and the Loewner inequality by continuity.

## 3. Complete self-contained proof

### Step 1: Reduction to strictly positive definite matrices

Assume first that P1d, P1i, P2d, P2i are all strictly positive definite (> 0). We prove the strict inequalities for all w in (0, 1) and all k >= 1 in Steps 2 to 5, and then recover the general positive semidefinite case by continuity in Step 6.

### Step 2: Algebraic rewriting and symmetric linearization

For w in (0, 1), define the linear matrix polynomials

    P1_tilde(w) = w P1(w) = P1d + w P1i,
    P2_tilde(w) = (1 - w) P2(w) = P2d + (1 - w) P2i,

and the quadratic matrix polynomial

    M(w) = w(1 - w)(P1(w) + P2(w)) = (1 - w) P1_tilde(w) + w P2_tilde(w)
         = -w^2 Q + w (Q + P2d - P1d) + P1d,

where Q = P1i + P2i > 0. Then

    P(w) = (P1(w)^{-1} + P2(w)^{-1})^{-1}
         = P1(w) (P1(w) + P2(w))^{-1} P2(w)
         = P1_tilde(w) M(w)^{-1} P2_tilde(w),

since the scalar factor w(1 - w) cancels between P1_tilde(w) P2_tilde(w) and M(w)^{-1}. Symmetry of P(w) for real w follows from the inverse-sum form. Taking determinants gives

    det P(w) = det P1_tilde(w) * det P2_tilde(w) / det M(w).   (A)

Set A = Q^{-1/2} P1d Q^{-1/2} > 0, B = Q^{-1/2} P2d Q^{-1/2} > 0, and S = I + B - A. Define

    L(w) = w^2 I - w S - A,

so that M(w) = -Q^{1/2} L(w) Q^{1/2} and M(w)^{-1} = -Q^{-1/2} L(w)^{-1} Q^{-1/2}.

Introduce the real symmetric 2n x 2n block matrix

    H = [[0, A^{1/2}],
         [A^{1/2}, S]].

For any complex w != 0, the Schur complement of the upper-left block w I_n in w I_{2n} - H gives

    det(w I_{2n} - H) = det(w I_n) det(w I_n - S - w^{-1} A) = det(w^2 I_n - w S - A) = det L(w).

By continuity, det(w I_{2n} - H) = det L(w) holds for all w in C. Hence

    det M(w) = (-1)^n det(Q) det(w I_{2n} - H).   (B)

### Step 3: Realness and location of the eigenvalues of H

Because H is real symmetric, it has 2n real eigenvalues (counted with multiplicity) and admits an orthonormal eigenbasis z_1, ..., z_{2n} in R^{2n}.

1. No eigenvalue lies in [0, 1]. For every w in [0, 1], M(w) = (1-w) P1d + w P2d + w(1-w) Q is strictly positive definite, so det M(w) > 0 and det(w I_{2n} - H) != 0.

2. Exactly n eigenvalues lie in (-infinity, 0) and exactly n lie in (1, +infinity). With the invertible block matrix

    T = [[I_n, 0],
         [-1/2 S A^{-1/2}, I_n]],

direct multiplication gives

    T H T^T = [[0, A^{1/2}],
               [A^{1/2}, 0]].

This symmetric matrix has eigenvalues +sigma_j and -sigma_j where sigma_1, ..., sigma_n > 0 are the eigenvalues of A^{1/2}, so it has n negative and n positive eigenvalues. By Sylvester's law of inertia, so does H. Since no eigenvalue lies in [0, 1], we may order the eigenvalues of H as

    -alpha_n <= ... <= -alpha_1 < 0 < 1 < 1 + beta_1 <= ... <= 1 + beta_n,

with alpha_j > 0 and beta_j > 0 for all j = 1, ..., n. By (B),

    det M(w) = det(Q) * prod_{j=1}^n (w + alpha_j) * prod_{j=1}^n (1 + beta_j - w).   (C)

### Step 4: Proof of Eq. (7a)

Let 0 < gamma_1 <= ... <= gamma_n be the eigenvalues of P1i^{-1/2} P1d P1i^{-1/2}, and let 0 < delta_1 <= ... <= delta_n be the eigenvalues of P2i^{-1/2} P2d P2i^{-1/2}. Then

    det P1_tilde(w) = det(P1i) * prod_{j=1}^n (w + gamma_j),
    det P2_tilde(w) = det(P2i) * prod_{j=1}^n (1 + delta_j - w).

For any t > 0, put w = -t < 0. Then

    M(-t) = (1 + t) P1_tilde(-t) - t P2_tilde(-t) < (1 + t) P1_tilde(-t),

since P2_tilde(-t) = P2d + (1 + t) P2i > 0. If W is any subspace on which M(-t) >= 0, then for every nonzero x in W, x^T P1_tilde(-t) x > (1 + t)^{-1} x^T M(-t) x >= 0, so P1_tilde(-t) is positive definite on W, giving dim W <= n_+(P1_tilde(-t)) and thus n_{>=0}(M(-t)) <= n_+(P1_tilde(-t)).

For t > 0, the Schur complement of t I_n in H + t I_{2n} is (S + t I_n) - t^{-1} A = t^{-1} L(-t). By Sylvester's law of inertia, H + t I_{2n} is congruent to diag(t I_n, t^{-1} L(-t)), so the number of nonpositive eigenvalues of H + t I_{2n} equals the number of nonpositive eigenvalues of L(-t), which equals n_{>=0}(M(-t)) since M(-t) = -Q^{1/2} L(-t) Q^{1/2}. Thus

    #{i : alpha_i >= t} = n_{>=0}(M(-t)) <= n_+(P1_tilde(-t)) = #{i : gamma_i > t}.

Evaluating at t = gamma_j yields #{i : alpha_i >= gamma_j} <= #{i : gamma_i > gamma_j} <= n - j, forcing alpha_j < gamma_j strictly for all j = 1, ..., n (including repeated eigenvalues). By the symmetry w -> 1 - w exchanging (P1d, P1i) with (P2d, P2i), beta_j < delta_j strictly for all j = 1, ..., n.

Substituting into (A) and taking logarithms gives

    ln det P(w) = const + sum_{j=1}^n [ln(w + gamma_j) - ln(w + alpha_j)]
                        + sum_{j=1}^n [ln(1 + delta_j - w) - ln(1 + beta_j - w)].

Since d^{2k}/dw^{2k} ln(w + c) = -(2k - 1)! (w + c)^{-2k} and d^{2k}/dw^{2k} ln(c - w) = -(2k - 1)! (c - w)^{-2k}, differentiating 2k times yields

    d^{2k}/dw^{2k} ln det P(w)
      = (2k - 1)! sum_{j=1}^n [(w + alpha_j)^{-2k} - (w + gamma_j)^{-2k}]
      + (2k - 1)! sum_{j=1}^n [(1 + beta_j - w)^{-2k} - (1 + delta_j - w)^{-2k}] > 0

for all w in (0, 1) and all k >= 1.

### Step 5: Proof of Eq. (7b) and Loewner matrix convexity

Let lambda_1, ..., lambda_{2n} be the eigenvalues of H (lambda_j = -alpha_j < 0 for j = 1, ..., n and lambda_{n+l} = 1 + beta_l > 1 for l = 1, ..., n), with orthonormal eigenvectors z_j = (x_j, y_j)^T in R^{2n}. From H z_j = lambda_j z_j and lambda_j != 0, we have x_j = lambda_j^{-1} A^{1/2} y_j, y_j != 0, and L(lambda_j) y_j = 0.

The (2, 2) block of the resolvent (w I_{2n} - H)^{-1} = sum_{j=1}^{2n} z_j z_j^T / (w - lambda_j) is w L(w)^{-1}. Using 1 / (w (w - lambda_j)) = (1 / lambda_j)(1 / (w - lambda_j) - 1 / w), we get

    L(w)^{-1} = sum_{j=1}^{2n} y_j y_j^T / (lambda_j (w - lambda_j)) - (1 / w) sum_{j=1}^{2n} y_j y_j^T / lambda_j.

Direct multiplication verifies

    H^{-1} = [[-A^{-1/2} S A^{-1/2}, A^{-1/2}],
              [A^{-1/2}, 0]],

whose (2, 2) block is zero, so sum y_j y_j^T / lambda_j = 0. With v_j = Q^{-1/2} y_j != 0, we have M(lambda_j) v_j = 0 and

    M(w)^{-1} = -sum_{j=1}^{2n} v_j v_j^T / (lambda_j (w - lambda_j)).

Substituting into P(w) = P1_tilde(w) M(w)^{-1} P2_tilde(w) and dividing each degree-<=2 matrix polynomial F_j(w) = P1_tilde(w) v_j v_j^T P2_tilde(w) by (w - lambda_j) gives

    P(w) = G(w) - sum_{j=1}^{2n} (1 / lambda_j) F_j(lambda_j) / (w - lambda_j),

where G(w) is a matrix polynomial. As w -> infinity, P(w) -> P_inf = (P1i^{-1} + P2i^{-1})^{-1} and the fractions vanish, so G(w) = P_inf identically.

From M(lambda_j) v_j = (1 - lambda_j) P1_tilde(lambda_j) v_j + lambda_j P2_tilde(lambda_j) v_j = 0, setting u_j = P1_tilde(lambda_j) v_j gives P2_tilde(lambda_j) v_j = -((1 - lambda_j) / lambda_j) u_j and

    -(1 / lambda_j) F_j(lambda_j) = ((1 - lambda_j) / lambda_j^2) u_j u_j^T.

Each u_j is nonzero because P2_tilde(lambda_j) > 0 for lambda_j < 0 and P1_tilde(lambda_j) > 0 for lambda_j > 1. Separating negative and positive poles gives the exact partial fraction decomposition

    P(w) = P_inf + sum_{j=1}^n R_j / (w + alpha_j) + sum_{l=1}^n S_l / (1 + beta_l - w),   (D)

where

    R_j = ((1 + alpha_j) / alpha_j^2) u_j u_j^T >= 0,
    S_l = (beta_l / (1 + beta_l)^2) u_{n+l} u_{n+l}^T >= 0.

Differentiating (D) 2k times gives, for every integer k >= 1 and w in (0, 1),

    d^{2k}/dw^{2k} P(w) = (2k)! sum_{j=1}^n R_j / (w + alpha_j)^{2k+1}
                        + (2k)! sum_{l=1}^n S_l / (1 + beta_l - w)^{2k+1} >= 0.   (E)

Every R_j and S_l is nonzero rank-1 positive semidefinite with positive trace, so d^{2k}/dw^{2k} tr{P(w)} > 0, proving Eq. (7b).

Remark on strict Loewner positivity in the PD case: if x != 0 satisfied x^T (d^{2k}/dw^{2k} P(w)) x = 0, then x would be orthogonal to every u_j, making x^T P(w) x identically constant equal to x^T P_inf x. However, as w -> 0^+, P(w) = P2(0) - w P2(0) P1d^{-1} P2(0) + O(w^2) with P2(0) P1d^{-1} P2(0) > 0, a contradiction. Thus d^{2k}/dw^{2k} P(w) > 0 strictly when all four matrices are PD.

### Step 6: Extension to general positive semidefinite matrices

For general P1d, P1i, P2d, P2i >= 0 with P1d + P1i > 0 and P2d + P2i > 0, set P1d^{(eps)} = P1d + eps I, P1i^{(eps)} = P1i + eps I, P2d^{(eps)} = P2d + eps I, P2i^{(eps)} = P2i + eps I for eps > 0.

Fix any w_0 in (0, 1). At (z, eps) = (w_0, 0), P1(w_0), P2(w_0), and P1(w_0)^{-1} + P2(w_0)^{-1} are strictly positive definite, so their determinants are strictly positive. By continuity of the determinant, there exist r > 0 (with [w_0 - r, w_0 + r] subset (0, 1)) and eps_0 > 0 such that on the compact set {(z, eps) : |z - w_0| <= r, 0 <= eps <= eps_0}, the determinants of P1^{(eps)}(z), P2^{(eps)}(z), and P1^{(eps)}(z)^{-1} + P2^{(eps)}(z)^{-1} stay bounded away from zero.

Hence P^{(eps)}(z) and a single-valued branch of ln det P^{(eps)}(z) (agreeing with the real logarithm on [w_0 - r, w_0 + r]) are holomorphic on |z - w_0| <= r and converge uniformly to P(z) and ln det P(z) as eps -> 0^+. By Cauchy's integral formula, every derivative at w_0 converges as eps -> 0^+. Because [0, +infinity) and the positive semidefinite cone are closed, taking eps -> 0^+ yields

    d^{2k}/dw^{2k} ln det P(w_0) >= 0,
    d^{2k}/dw^{2k} P(w_0) >= 0,
    d^{2k}/dw^{2k} tr{P(w_0)} >= 0

for all w_0 in (0, 1) and all integers k >= 1. QED.

## 4. Independent verification

Independent gate verification (`swarm6/gate/li-split-cif/GATE.md`, verdict PASS, 29 December 2026):

- Source check: all hypotheses, definitions (Eq. (1)), and conjecture statements (Eqs. (7a) and (7b)) checked verbatim against all 10 pages of arXiv:2606.27260v1.
- Prior-work search (29 December 2026): three web searches across arXiv, Google Scholar, and Zenodo found only the June 2026 preprint and Hao Li's earlier second- and fourth-order Split CIF papers. No prior proof or counterexample was found.
- Numerical checks in 60-digit mpmath (`gate_verify.py`, orders 2k = 2, 4, 6, 8, 10): 17 PD cases (5 repeated-eigenvalue, 12 random for n = 1, 2, 3, 4). All passed exact algebraic identities, T H T^T, H^{-1}, inertia, strict inequalities alpha_j < gamma_j and beta_j < delta_j, partial fraction decomposition (D), and strict positivity of d^{2k}/dw^{2k} P(w). Max relative error against independent `mp.diff(..., method='quad')` was <= 4.127e-59 for ln det P(w) and <= 1.202e-58 for tr{P(w)}.
- Numerical checks in 70-digit mpmath (`gate_verify_psd.py`, 64-point Cauchy contour with r = 0.05, orders 2k = 2, 4, 6, 8, 10): 9 PSD/singular cases (Kalman, CI, P1d = 0, P1i = 0, and 5 rank-deficient n = 3 cases of ranks 1 and 2). All passed (min values >= -2.261e-52; `rankdef_n3_t1` showed a genuine zero eigenvalue -6.603e-62, consistent with non-strict Loewner convexity in the PSD case).

No Lean 4 formalisation exists yet. The PD case uses only the real symmetric spectral theorem, Sylvester's law of inertia, Schur complements, polynomial division, and elementary derivatives, making it a strong candidate for future Lean 4 formalisation.

Note: this proof and its independent gate check were produced by AI agents. No human expert has reviewed this result.
