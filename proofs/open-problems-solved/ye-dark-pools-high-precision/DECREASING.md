# Participation and adverse selection can fall with precision (Ye, arXiv:1612.08486v1, Remark 1)

Status: paper proof, 28 December 2026, checked by a second AI session; no Lean, not refereed. Numbers marked "computed" are floating point, except the certificate of [kraw.py](kraw.py).
Notation: sigma_v = 1, sigma = 1/sigma_e, rho = mu_z/mu, A = a, F = c.d.f. of Z, AS = Rbar - R (R is the paper's lower execution rate), P = gamma_d minus the wrong-direction share. "Falls with precision" means strictly decreasing in sigma.

Hypotheses used (pp. 11-12): Z+, Z- identical and continuously distributed on [0, inf) with mean mu_z/2; G in C^2 on [0, dbar], G' + x G'' >= 0 on [0, 1]. Added by us: Z+, Z- independent, with a density bounded by M; G(0) = 0, G(x) > 0 for x > 0; dbar > 1.

## Theorem A (a family of equilibria in which the dark pool empties of informed traders)

Put m = E min(1, Z-/Z+) (so m < 1) and f(d) = d(1 - m) - 1/(1 + rho(1 - G(d))). Suppose d* in (0,1) has f(d*) = 0 and f'(d*) != 0. Then for all small sigma_e there is an equilibrium, unique near (d0, d1) = (0, d*), with d_i := 2B(s_i) - 1, and along it both P and AS are positive, tend to 0, and fall strictly with precision.

Such a d* exists, is unique in (0,1) and has f'(d*) > 0 whenever 1 - m > 1/(1 + rho(1 - G(1))). Proof: let h(d) = 1/(1 + rho(1 - G(d))) and k = h/d. Then k' = (h/d^2)(rho d G' h - 1), and rho d G' h is nondecreasing because (xG')' >= 0, so k first falls and then does not fall. Since k(0+) is infinite and k(1) < 1 - m, k = 1 - m has exactly one root, in the falling part, where f' > 0. The condition holds for every admissible law and G once rho is large.

Example: Z+, Z- exponential with mean 5, mu = 1, G(d) = d/2 on [0,2]. Then m = ln 2, rho = 10, f(d) = 0 reads d(1 - ln 2)(11 - 5d) = 1, with one root d* = 0.352857... in (0,1), f'(d*) > 0.

### Proof

1. Variables. t_i = s_i sigma, a_i = atanh d_i = t_i sigma (since B(s) = (1 + tanh(s sigma^2))/2). The right and wrong dark shares are g = Phi(t1 - sigma) - Phi(t0 - sigma), w = Phi(t1 + sigma) - Phi(t0 + sigma). With eta = phi(sigma)/sigma and lambda = 1/sigma^2 one has g = eta I+, w = eta I-, I± = integral from a0 to a1 of exp(±a - lambda a^2/2) da.
2. Rates. Let H(x,y) = E min(1, (y + V)/(x + U)), U, V independent with law F. Then R = H(x,y), Rbar = H(y,x) with x = mu g/alpha_d, y = mu w/alpha_d, alpha_d = G(d1) - G(d0) (eqs. (2), (3), (28)). So x = mu eta X, y = mu eta Y, X = I+/alpha_d, Y = I-/alpha_d.
3. H is C^1 on x, y >= 0 near 0. H_y = E[1/(x+U); y+V < x+U] and H_x = -E[(y+V)/(x+U)^2; y+V < x+U]. Both integrands are at most 1/(x+U) and P(y+V < x+U) <= M(x+U), so they are bounded by M; dominated convergence gives continuity (P(V = U) = 0). For 0 < y <= 2x or 0 < x <= 2y the derivatives are Lipschitz with constant at most C(1 + |log(x+y)|): differentiate E[F(x-y+U)/(x+U)] and its companion; the terms are bounded by a constant times the integral of f(u)/(x+u) and of F(u+x-y)f(u)/(x+u)^2, and F(u+x-y) <= M(u + |x-y|) <= M(u + x + y).
4. Equations. a := A/sigma_v = (ge - we)/(ge + we + (1 - G(d1)) rho) with ge = Phi(sigma - t1), we = Phi(-sigma - t1) (eqs. (1), (22), (23), (27)); ge = 1 - O(eta), we = O(eta). Eq. (19) is d0 (Rbar + R) = Rbar - R. Eq. (20) is d1 (2 - R - Rbar) + (Rbar - R) - 2a = 0. Put d0 = eta e. Then (19) reads
   F1 := e (R + Rbar) - (Rbar - R)/eta = 0, where (Rbar - R)/eta = mu (X - Y) times the integral over tau in [0,1] of (H_y - H_x)(y + tau(x-y), x - tau(x-y)).
   F1 and F2 (the left side of (20)) are C^1 in (e, d1) and continuous down to eta = 0.
5. Limit. At eta = 0: R = Rbar = m, a = 1/(1 + rho(1 - G(d1))), so F2 = 2 f(d1). F1 = 2m e - mu K (I+ - I-)/alpha_d, where K = E[V/U^2 + 1/U; V < U] > 0 and I+ - I- = 2(cosh a1 - 1). So d1 = d*, e* = mu K (cosh(atanh d*) - 1)/(m G(d*)) > 0. The Jacobian is triangular with entries 2m and 2 f'(d*), both nonzero. The parametric implicit function theorem gives a unique root near (e*, d*) for every large sigma. It has 0 < d0 < d1 < 1 and Rbar > R > 0, so it is an equilibrium (p. 25: cutoffs solving (19), (20) with 0 < s0 < s1 give one).
6. Derivatives. For finite sigma everything is differentiable. eta' = -eta sigma (1 + o(1)), and d(eta e)/d sigma tends to 0, so a0 moves by o(1). By step 3, x (1 + |log x|) sigma tends to 0, so differentiating F1 in sigma gives only o(1) terms: the eta'/eta term multiplies a difference of gradients of size O(x |log x|). F2 has partial derivative O(eta sigma) in sigma. Hence e'(sigma) and d1'(sigma) tend to 0.
7. Conclusion. AS = eta e (R + Rbar), so AS' = eta' 2m e* (1 + o(1)) < 0. P = g - w = eta (I+ - I-), so P' = eta' 2(cosh(atanh d*) - 1)(1 + o(1)) < 0. QED

Computed, exponential example: sigma = 3, 4, 5, 6 give AS = 2.27e-4, 5.20e-6, 4.63e-8, 1.58e-10 and P = 2.01e-4, 4.59e-6, 4.08e-8, 1.39e-10 (d1 -> 0.352858).

## Theorem B (a family with positive limits, the shape drawn in the paper)

Take mu = 1, G(d) = d/2 on [0,2], and Z+, Z- independent with the law: uniform on [z_i - h, z_i + h] with probability p_i, z = (0.1, 0.4, 40), p = (0.3, 0.65, 0.05) (mean 2.29, mu_z = 4.58). For all small h > 0 and then all small sigma_e there is an equilibrium with AS -> about 0.1369 and P -> about 0.0306, and both fall strictly with precision.

### Proof

1. As sigma -> inf with d0 -> d in (0,1), t1 - sigma -> u finite: d1 -> 1, 1 - d1 is o(eps), eps = Phi(-sigma). With q = 1 - Phi(u), kappa = sqrt((1+d)/(1-d)): g = 1 - q - kappa eps + o(eps), w = eps/kappa + o(eps), alpha_d = (1-d)/2 + o(eps), a = q/(q + rho/2) + o(eps). At eps = 0 the equations are d (Rbar + R) = Rbar - R and R = (rho/2)/(q + rho/2) (that is, 1 - R = a), with x = 2(1-q)/(1-d), y = 0.
2. At h = 0 and x in (0.02, 0.28): V < x + U holds exactly when the level of V is not above the level of U. So R, Rbar and their derivatives are explicit rational functions of x. [kraw.py](kraw.py) (computed, interval arithmetic, Krawczyk test) certifies a unique root in a box of radius 1e-12 around d = 0.0887672611637, q = 0.9693592018411 (x = 0.06725), with nonzero determinant, and on that box
   d(AS)/d eps = 0.42202 > 0, dP/d eps = 0.32206 > 0.
3. For 0 < h < 0.005 the indicator pattern is unchanged for x in (0.03, 0.27), so H near (x, 0) is an average of a smooth function over the bumps and converges in C^1 (indeed C^2) to the h = 0 function. The nondegenerate root and both signs persist.
4. For finite sigma, H(x,y) is smooth near (x, 0) and the eps corrections and their derivatives converge as in step 1 (Mills' ratio; the same estimates as steps 5.2-5.4 of the [PROOF.md](PROOF.md)). The implicit function theorem gives a branch with d(AS)/d eps and dP/d eps tending to the values above. eps falls as precision rises, so both fall. QED

Computed, h = 0.01: sigma = 4, 5, 6 give AS = 0.136954, 0.136941, 0.1369408 and P = 0.030695, 0.030685, 0.030684.
Theorem A does not apply to this law: 1 - m = 0.193 is below the threshold 0.304.

## The increasing instance

The instance in which both quantities increase is in [REPAIR.md](REPAIR.md).

## Not proved

A sign for every law and G (it depends on them). Which family is the only or the selected equilibrium. Anything for the paper's Gamma(30, 1) example beyond the earlier computation. dbar = 1. Dependent Z+, Z-. Densities unbounded at zero (the limit of H_y can be infinite there). Nothing about the 2024 journal version (not opened).
