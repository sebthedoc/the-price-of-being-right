# Crowded Markets, continuous time: proof as changes to the project's 2018 proof

Paper proof, not checked in Lean. Base: the 2018 proof in [PROOF.md](PROOF.md) (P) and [VERIFICATION.md](VERIFICATION.md) (V). Source: Kyle, Obizhaeva and Wang, Trading in Crowded Markets, version of 17 February 2025 (jfqa.org PDF), model p. 7-8 and 23-27, equations (A-15) to (A-36), condition (13). The journal version was not read.

Admissibility: the budget rule is (A20) of the 2018 paper, added here as the admissibility rule. The 2025 paper states a transversality condition (A-37) instead; under a rule requiring it of every competing plan the statement would change.

## Statement

N >= 3, r, A, alpha_D, sigma_D, alpha_G, sigma_G > 0, tau_H > tau_L >= 0, theta in [0,1], 0 <= rho < 1. (A-31)-(A-36) have a solution with gamma_P > 0, gamma_S > 0 and Q = [[psi_nn,psi_nx],[psi_nx,psi_xx]] <= 0 if and only if (13) holds:

    theta < 1 - (N/(N-1)) ((1-rho)/(2+(N-2)rho)) sqrt(tau_H)/(sqrt(tau_H)-sqrt(tau_L)).

At such a solution the paper's plan is best among plans obeying the budget rule. Only if: no equilibrium with trade with a C^2 value function solving the Bellman equation exists when (13) fails. rho = theta = 0 is Problem 65.

## The dictionary

n = N, h = sqrt(tau_H), t = sqrt(tau_L), D = (1-rho)(1+(n-1)rho), F = (theta-rho)h+(1-theta)t.
hb = (1-theta)(h-t)/(1-rho) + F/D, tb = F/D (the square roots called tau-breve in (A-16); tb may be negative).
w = (hb, (n-1)tb)', B = 1'w, a^ = sqrt(tau_0)/B, which is (A-15). k = (k_H,k_L) = (h, theta h+(1-theta)t).
S0 = [[1,rho],[rho,(1+(n-2)rho)/(n-1)]], positive definite; W = S0 + a^^2 11' (the covariance rate in (A-21)).

Three identities:
(i) S0 w = k. Hence theta_vec := W w = k + a^ sqrt(tau_0) 1, and by (A-30) the matrix of the a_i is -beta I + theta_vec w', beta = alpha_G+tau. This is P's form.
(ii) w'W w = tau of Lemma 2 of the paper (= tau_0 + h hb + (n-1) tb k_L).
(iii) S0^{-1} 1 = (1, n-1)'/(1+(n-1)rho). So with N' = n/(1+(n-1)rho), n0 = 1/(1+a^^2 N'), n0' = n0/(1+(n-1)rho): W^{-1}1 = n0' (1,n-1)'.

So (A-31)-(A-36) are P's equations (e1)-(e3) with w, W as above: the right side of (e2) is sqrt(tau_0) w + a^ Q 1, and u = (1,(n-2)/2), v = (1,-1) are unchanged.

## Changes in P

Lemma 1 (Q <= 0 because a trader may stop): unchanged, W is positive definite. Lemma 2 (Q <= 0 iff Sigma = K^{1/2}): unchanged, it uses only w'Ww = tau.
Lemma 3: det W = D (1+a^^2 N')/(n-1), so kappa = eta T (C^2+CT+d) n0' (n-1)/(omega B^2 (1-rho)).
Constants: E = v'Wu = (1-rho) n/(2(n-1)). P = theta_vec'u = h + m k_L + tau_0 n/(2B) > 0, m = (n-2)/2. Delta = m hb - (n-1) tb = -[u,w].
Brackets: [v,W^{-1}1] = n0' n, [u,W^{-1}1] = n0' n/2, [w,W^{-1}1] = n0'(n-1)(hb-tb), [v,w] = B.
Formula (g) is the same with n0' for n0 and hb-tb for t_H-t_L:

    gamma G = -(sigma+r/2)(eta n0' n/2 - omega B Delta/T) + (omega P/T) eta n0'(n-1)(hb-tb) - (kappa E/T) G,
    G = eta n0' n + omega B^2/T.

Sign of Delta. Using tb = F/D and hb = h-(n-1) rho tb, (n-2)h > (n-1)(2+(n-2)rho) tb is Delta > 0, and it rearranges to
(1-theta)(h-t) > n(1-rho)h/((n-1)(2+(n-2)rho)), which is (13). So sign Delta is exactly (13).

Only if (Delta <= 0). rho cancels: kappa E omega B^2/T^2 = (eta n0'/T)(n/2)(C^2+CT+d), and sigma eta n0' n/2 = (eta n0'/T)(n/2)(C^2+d). As in P,
gamma G < (eta n0' omega/T) [ P (n-1)(hb-tb) - (3n/2) tau ].
The bracket is <= 0. Note hb - tb = (1-theta)(h-t)/(1-rho) >= 0 and B > 0, so hb > 0; Delta <= 0 then gives (n-1)tb >= m hb > 0. First,
(n-1)(hb-tb)(h+m k_L) <= (n-1) hb h + (n-1) k_L (m hb - m tb) <= (n-1) hb h + (n-1) k_L tb n/2 <= (3n/2)(h hb + (n-1) tb k_L).
Second, (n-1)(hb-tb) <= 3hb + 3(n-1)tb, since (n-4)hb <= (n-2)hb <= 2(n-1)tb. Multiply the second by tau_0 n/(2B), add the first, use (ii). So gamma < 0.

If (Delta > 0): P's argument word for word. It uses E > 0, P > 0, B > 0, gamma(0) = (sigma+r/2)Delta/B > 0, |W^{-1/2}1|^2 = n0 N' (so nu >= n0 > 0), and the bound on gamma for large kappa with |hb-tb|.

## Changes in V

Theorem 1 (the plan is best): the model is P's with W and w above; D and h have covariance rate a^ sigma_D 1 (A-21). Lemma 1 there uses v'Wv = 2E, which holds: v'S0 v = (1-rho) n/(n-1). The eigenvalues of -beta I + theta_vec w' are -beta and -alpha_G by (ii). Lemmas 2 and 3 and the comparison use nothing else about W.

Theorem 2 (every C^2 value function is the quadratic exponential): all steps hold; the dependence determinant gives y = a^ n0' x with x = 2 + (r+beta)/gamma. The last step is in fact shorter. With mu = u'Wu, rho_g = x-2, and Cauchy-Schwarz exactly as in V (|W^{-1/2}1|^2 = n0 N' = n0' n, tau < r+beta = gamma rho_g),
(b'l)/ell^2 >= gamma a^^2 n0' [ rho_g n0' x^2 mu - rho_g x n/2 + E n0' x^2 ] - gamma rho_g a^^2 n0' [ n0' x^2 mu - x n + n ]
           = gamma a^^2 n0' [ E n0' x^2 + rho_g^2 n/2 ] > 0.
The mu terms cancel, so no identity for mu is needed (V's identity is false for rho != 0, but it is not needed).
